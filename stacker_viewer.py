#!/usr/bin/env python3
"""PhotoStacker併用ビューア (Windows / Python 3.8+, 標準ライブラリ + Pillow)

VRCPhotoStacker (VRChat Photo Manager) が圧縮・移動した写真を読み取り専用で
索引し、「撮ったときのアカウント」ごとに表示するPC用ビューア。
圧縮・移動は VRCPhotoStacker の担当で、本ツールは対象ファイルに一切触らない
(移動・変更・削除をしない。対象フォルダ内にも何も書かない)。

使い方:
  python stacker_viewer.py              # GUIを開く (起動時に差分スキャン)
  python stacker_viewer.py gui          # 同上
  python stacker_viewer.py scan         # 索引を更新する (CLI)
  python stacker_viewer.py inspect 写真.jpg   # 判定根拠を表示
  python stacker_viewer.py fix-unknown  # _unknown を再判定
  python stacker_viewer.py diagnose     # 環境診断

撮影アカウントの特定 (旧ツール vrchat_sorter / 前作ミカエスと同方式):
  圧縮後の写真はファイル名が VRChat 標準のまま残る
  (VRChat_YYYY-MM-DD_HH-MM-SS.mmm_横x縦.jpg など、拡張子だけ変化する)。
  ファイル自体にアカウント情報は無いので、VRChat のログと照合して特定する。
  1. ログの撮影記録 (Took screenshot to:) の元PNGファイル名と、対象写真の
     ファイル名 stem (拡張子を除いた部分) を照合する
  2. 無ければ、撮影日時より前で最後のログインから推定する
  3. どれも決まらなければ _unknown (後から「再判定」で再分類できる)
  ログが残っている期間の写真しか特定できない。
  _unknown や誤判定は、画面から手動でアカウントを割り当てることもできる
  (手動割り当ては再スキャン・再判定で上書きされない)。
  表示名は aliases.txt (表示名 または usr_ID = 表示名) で変換できる。
"""
import argparse
import glob
import hashlib
import json
import os
import queue
import re
import sqlite3
import subprocess
import sys
import threading
import time
from datetime import datetime
from pathlib import Path

try:
    from PIL import Image
except ImportError:  # Pillow が無い環境でも inspect/diagnose の一部は動かす
    Image = None

APP_NAME = "PhotoStacker併用ビューア"
HOME = Path(os.path.expanduser("~"))
SCRIPT_DIR = Path(__file__).resolve().parent
DEFAULT_LOG_DIR = HOME / "AppData" / "LocalLow" / "VRChat" / "VRChat"
CONFIG_PATH = SCRIPT_DIR / "stacker_viewer_config.json"
DB_PATH = SCRIPT_DIR / "stacker_viewer.db"
THUMB_DIR = SCRIPT_DIR / ".thumbs"
DEFAULT_ALIASES = SCRIPT_DIR / "aliases.txt"

# ---- 旧ツールと同一の正規表現 ----
FNAME_RE = re.compile(
    r"VRChat_(\d{4})-(\d{2})-(\d{2})_(\d{2})-(\d{2})-(\d{2})(?:\.(\d{1,3}))?")
LOGIN_RE = re.compile(
    r"^(\d{4}\.\d{2}\.\d{2} \d{2}:\d{2}:\d{2}).*User Authenticated: (.+?)(?: \((usr_[0-9a-f-]+)\))?\s*$"
)
SHOT_RE = re.compile(r"Took screenshot to:\s*(.+?)\s*$")
TS_RE = re.compile(r"^(\d{4}\.\d{2}\.\d{2} \d{2}:\d{2}:\d{2})")
LOCAL_RE = re.compile(r'Initialized PlayerAPI "(.+?)" is local')
JOIN_RE = re.compile(r"OnPlayerJoined (.+?) \((usr_[0-9a-f-]+)\)")
INVALID = re.compile(r'[<>:"/\\|?*\x00-\x1f]')
USR_RE = re.compile(r"usr_[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12}")

UNKNOWN = "_unknown"
IMAGE_EXTS = {".jpg", ".jpeg", ".webp", ".png"}
SOURCE_LABELS = {
    "shot": "ログの撮影記録",
    "estimate": "ログイン履歴からの推定",
    "manual": "手動割り当て",
    "unknown": "不明",
}


def find_icon_path():
    """ウィンドウアイコン (stacker_viewer.ico) の場所を探す。
    アプリと同じフォルダを優先し、EXE化時は _MEIPASS 展開先も候補にする。
    無ければ None (デフォルトアイコンのまま起動する)。"""
    candidates = [SCRIPT_DIR / "stacker_viewer.ico"]
    meipass = getattr(sys, "_MEIPASS", None)
    if meipass:
        candidates.append(Path(meipass) / "stacker_viewer.ico")
    for cand in candidates:
        try:
            if cand.exists():
                return cand
        except OSError:
            continue
    return None


# ---------- ログ ----------
def log_msg(msg: str):
    line = f"{datetime.now():%Y-%m-%d %H:%M:%S} {msg}"
    print(line, flush=True)
    try:
        log_path = SCRIPT_DIR / "stacker_viewer.log"
        if log_path.exists() and log_path.stat().st_size > 5_000_000:
            log_path.unlink()
        with open(log_path, "a", encoding="utf-8") as f:
            f.write(line + "\n")
    except OSError:
        pass


# ---------- 旧ツールと同一の名前処理 ----------
def safe_name(name: str) -> str:
    """名前に使えない文字を _ に置換する (旧 safe_name と同一)"""
    name = INVALID.sub("_", name).strip(" .")
    return name or UNKNOWN


def load_aliases(path: Path) -> dict:
    """aliases.txt: 「表示名 または usr_ID = 表示名」を1行ずつ。#以降はコメント (旧と同一)"""
    aliases = {}
    try:
        with open(path, "r", encoding="utf-8-sig") as f:
            for line in f:
                line = line.split("#", 1)[0].strip()
                if "=" in line:
                    k, v = line.split("=", 1)
                    if k.strip() and v.strip():
                        aliases[k.strip()] = v.strip()
    except OSError:
        pass
    return aliases


# ---------- 設定 ----------
DEFAULT_CONFIG = {
    "target_dirs": [],  # PhotoStacker の保存先フォルダ (複数可)
    "log_dir": str(DEFAULT_LOG_DIR),
    "aliases_path": str(DEFAULT_ALIASES),
}


def load_config(config_path: Path) -> dict:
    cfg = dict(DEFAULT_CONFIG)
    if config_path.exists():
        try:
            with open(config_path, "r", encoding="utf-8") as f:
                loaded = json.load(f)
            if isinstance(loaded, dict):
                cfg.update(loaded)
        except (OSError, ValueError) as e:
            print(f"設定ファイルが読めませんでした (既定値で続行): {e}")
    else:
        save_config(cfg, config_path)
    if not isinstance(cfg.get("target_dirs"), list):
        cfg["target_dirs"] = []
    return cfg


def save_config(config: dict, config_path: Path) -> bool:
    if config_path is None:
        return False
    try:
        config_path = Path(config_path)
        config_path.parent.mkdir(parents=True, exist_ok=True)
        with open(config_path, "w", encoding="utf-8") as f:
            json.dump(config, f, ensure_ascii=False, indent=2)
        return True
    except OSError:
        return False


# ---------- ログ解析 (旧 log_info と同一方法 + 増分解析) ----------
class LogIndex:
    """output_log_*.txt を全て解析する。ファイル=1インスタンスとして
    ファイルごとに current (そのインスタンスのアカウント) を追跡する。
    識別ロジック (正規表現・優先順位・推定方法) は旧ツールと同一。
    refresh() は前回から増えた分だけを追記解析する増分方式で、
    ファイルごとに読み済みバイト位置と解析結果を保持する。
    サイズが減った / 別ファイルに置き換わった場合は、そのファイルだけ全解析し直す。"""

    def __init__(self, log_dir: Path):
        self.log_dir = log_dir
        self.logins = []        # [(datetime, 表示名)] 時刻順
        self.shots = {}         # {写真ファイル名: 表示名}
        self.shots_by_stem = {}  # {写真ファイル名の stem: 表示名} 拡張子違いの照合用
        self.ids = {}           # {usr_ID: 表示名} (最新の対応)
        self.name_to_id = {}    # {表示名: usr_ID} (過去に観測した全対応。改名追随用)
        # path -> {ino, offset, partial, current, logins, shots, ids, name_ids}
        self._files = {}

    # 1行分の解析 (旧 log_info の行処理と同一)
    @staticmethod
    def _consume_line(rec: dict, line: str):
        if "User Authenticated" in line:  # 古い形式のログ
            m = LOGIN_RE.match(line)
            if m:
                rec["current"] = m.group(2)
                if m.group(3):
                    rec["ids"][m.group(3)] = rec["current"]
                    rec["name_ids"][rec["current"]] = m.group(3)
                t = datetime.strptime(m.group(1), "%Y.%m.%d %H:%M:%S")
                rec["logins"].append((t, rec["current"]))
        elif "is local" in line and "PlayerAPI" in line:
            # ワールドに入ったときに出る「自分自身」の行 (表示名入り)
            m = LOCAL_RE.search(line)
            if m:
                rec["current"] = m.group(1)
                ts = TS_RE.match(line)
                if ts:
                    t = datetime.strptime(ts.group(1), "%Y.%m.%d %H:%M:%S")
                    rec["logins"].append((t, rec["current"]))
        elif "OnPlayerJoined" in line:  # usr_ID -> 表示名の対応を集める
            m = JOIN_RE.search(line)
            if m:
                rec["ids"][m.group(2)] = m.group(1)
                rec["name_ids"][m.group(1)] = m.group(2)
        elif rec["current"] and "Took screenshot to:" in line:
            m = SHOT_RE.search(line)
            if m:
                fname = re.split(r"[\\/]", m.group(1))[-1]
                rec["shots"][fname] = rec["current"]

    def _consume_bytes(self, rec: dict, data: bytes):
        """バイト列を追記解析する。末尾の未完の行は次回に回す"""
        buf = rec["partial"] + data
        parts = buf.split(b"\n")
        rec["partial"] = parts.pop()  # 最後は改行で終わっていない行 (または空)
        for raw in parts:
            line = raw.decode("utf-8", errors="ignore").rstrip("\r")
            self._consume_line(rec, line)

    def refresh(self):
        files = sorted(glob.glob(str(self.log_dir / "output_log_*.txt")))
        changed = False
        # 消えたファイルの分は落とす
        for p in list(self._files):
            if p not in files:
                del self._files[p]
                changed = True
        for path in files:
            try:
                st = os.stat(path)
            except OSError:
                continue
            rec = self._files.get(path)
            if rec is None or rec["ino"] != st.st_ino or st.st_size < rec["offset"]:
                # 新規 / 別ファイル / 縮んだ -> そのファイルだけ全解析し直す
                rec = {"ino": st.st_ino, "offset": 0, "partial": b"",
                       "current": None, "logins": [], "shots": {}, "ids": {},
                       "name_ids": {}}
                self._files[path] = rec
                changed = True
            if st.st_size > rec["offset"]:
                try:
                    with open(path, "rb") as f:
                        f.seek(rec["offset"])
                        data = f.read()
                except OSError:
                    continue
                rec["offset"] += len(data)
                self._consume_bytes(rec, data)
                changed = True
        if changed:
            self._rebuild()

    def _rebuild(self):
        """ファイルごとの解析結果を、旧ツールと同じ順序 (ファイル名順) で統合する"""
        logins, shots, ids, name_ids = [], {}, {}, {}
        for path in sorted(self._files):
            rec = self._files[path]
            logins.extend(rec["logins"])
            shots.update(rec["shots"])
            ids.update(rec["ids"])
            name_ids.update(rec["name_ids"])
        logins.sort()
        self.logins, self.shots, self.ids = logins, shots, ids
        self.name_to_id = name_ids
        # 圧縮で拡張子が変わった写真と照合できるよう、stem でも引けるようにする
        self.shots_by_stem = {}
        for fname, name in shots.items():
            self.shots_by_stem[Path(fname).stem] = name

    def estimate_by_login(self, t: datetime):
        """撮影時刻以前で最後のログインから推定する (旧 author_from_logs の後段と同一)"""
        found = None
        for lt, name in self.logins:
            if lt <= t:
                found = name
            else:
                break
        return found

    def name_for_id(self, usr_id: str):
        return self.ids.get(usr_id)


def resolve_name(name: str, aliases: dict, ids: dict) -> str:
    """usr_ID は表示名に直し、aliases.txt があれば変換する (旧 resolve_name と同じ考え方)"""
    if name in aliases:
        return aliases[name]
    if name.startswith("usr_"):
        name = ids.get(name, name)
    return aliases.get(name, name)


def photo_time(path: Path) -> datetime:
    """ファイル名から撮影日時を取り出す (ミリ秒つき)。取れなければ更新時刻"""
    m = FNAME_RE.search(path.name)
    if m:
        y, mo, d, h, mi, s = (int(x) for x in m.groups()[:6])
        ms = int((m.group(7) or "0").ljust(3, "0"))
        return datetime(y, mo, d, h, mi, s, ms * 1000)
    return datetime.fromtimestamp(path.stat().st_mtime)


def shot_time_str(path: Path) -> str:
    """DB保存用の撮影日時文字列 (YYYY-MM-DD HH:MM:SS.mmm)"""
    t = photo_time(path)
    return t.strftime("%Y-%m-%d %H:%M:%S.") + f"{t.microsecond // 1000:03d}"


# ---------- スキャン状況 (GUI表示用。前作 ImportStatus の簡略版) ----------
class ScanStatus:
    # ETA (推定残り時間) を出す条件: 開始直後はペースが不安定なので出さない
    ETA_MIN_DONE = 3        # 処理済みがこの件数未満の間は ETA なし
    ETA_MIN_ELAPSED = 5.0   # バッチ開始からこの秒数未満の間は ETA なし

    def __init__(self):
        self._lock = threading.Lock()
        self._clock = time.monotonic  # テストで差し替え可能にするための時刻源
        self.current_file = ""
        self.added = 0       # 新規登録
        self.moved = 0       # 別パスへ付け替え
        self.updated = 0     # 変更を検出して更新
        self.failed = 0
        self.last_error = ""
        self.batch_total = 0
        self.batch_done = 0
        self.batch_active = False
        self._active_files = {}
        self.active_count = 0
        self._finished_at = None
        self._batch_started_at = None

    def set(self, **kw):
        with self._lock:
            for k, v in kw.items():
                setattr(self, k, v)

    def bump(self, field, by=1):
        with self._lock:
            setattr(self, field, getattr(self, field) + by)

    def begin_batch(self, total):
        with self._lock:
            self.batch_total = max(0, int(total))
            self.batch_done = 0
            self.batch_active = True
            self._finished_at = None
            self._batch_started_at = self._clock()

    def end_batch(self):
        """バッチ終了。処理済みを総数にそろえてゲージを必ず 100% に到達させる"""
        with self._lock:
            if self.batch_done < self.batch_total:
                self.batch_done = self.batch_total
            self.batch_active = False
            self._finished_at = self._clock()

    def begin_item(self, name):
        with self._lock:
            single = False
            if not self.batch_active:
                self.batch_total = 1
                self.batch_done = 0
                self.batch_active = True
                self._finished_at = None
                self._batch_started_at = self._clock()
                single = True
            self._active_files[name] = self._active_files.get(name, 0) + 1
            self.active_count += 1
            self.current_file = name
            return single

    def end_item(self, name, single=False):
        with self._lock:
            if self._active_files.get(name, 0) <= 1:
                self._active_files.pop(name, None)
            else:
                self._active_files[name] -= 1
            self.active_count = max(0, self.active_count - 1)
            if self.batch_active and self.batch_done < self.batch_total:
                self.batch_done += 1
            if single:
                if self.batch_done < self.batch_total:
                    self.batch_done = self.batch_total
                self.batch_active = False
                self._finished_at = self._clock()

    def _eta_seconds(self, now):
        """推定残り時間 (秒)。出せない状況では None (ロック保持中に呼ぶこと)"""
        if not self.batch_active or self.batch_total <= 1:
            return None
        remaining = self.batch_total - self.batch_done
        if remaining <= 0 or self._batch_started_at is None:
            return None
        if self.batch_done < self.ETA_MIN_DONE:
            return None
        elapsed = now - self._batch_started_at
        if elapsed < self.ETA_MIN_ELAPSED:
            return None
        return remaining * elapsed / self.batch_done

    def snapshot(self) -> dict:
        with self._lock:
            now = self._clock()
            recently_finished = (
                not self.batch_active and self.batch_total > 0
                and self._finished_at is not None
                and now - self._finished_at < 5)
            return {
                "current_file": self.current_file,
                "added": self.added,
                "moved": self.moved,
                "updated": self.updated,
                "failed": self.failed,
                "last_error": self.last_error,
                "total": self.batch_total,
                "processed": self.batch_done,
                "remaining": max(0, self.batch_total - self.batch_done),
                "batch_active": self.batch_active,
                "recently_finished": recently_finished,
                "active_count": self.active_count,
                "current_files": list(self._active_files.keys())[:3],
                "eta_seconds": self._eta_seconds(now),
            }


def format_eta(seconds) -> str:
    """推定残り時間を「あと約○秒 / あと約○分○秒 / あと約○時間○分」に整形する"""
    total = max(1, int(round(seconds)))
    if total < 60:
        return f"あと約{total}秒"
    if total < 3600:
        m, s = divmod(total, 60)
        return f"あと約{m}分{s}秒" if s else f"あと約{m}分"
    h, rest = divmod(total, 3600)
    m = rest // 60
    return f"あと約{h}時間{m}分" if m else f"あと約{h}時間"


# ---------- ビューア本体 (索引DB) ----------
class Viewer:
    """対象フォルダを読み取り専用で索引する。対象フォルダには一切書かない。
    DB・サムネイル・設定はアプリ側フォルダ (SCRIPT_DIR) に置く。"""

    def __init__(self, config: dict, status: ScanStatus = None,
                 db_path: Path = None, thumb_dir: Path = None):
        self.config = config
        self.config_path = CONFIG_PATH
        self.db_path = Path(db_path) if db_path else DB_PATH
        self.thumb_dir = Path(thumb_dir) if thumb_dir else THUMB_DIR
        self.status = status or ScanStatus()
        self.aliases_path = Path(config.get("aliases_path") or DEFAULT_ALIASES)
        self.aliases = load_aliases(self.aliases_path)
        self.log_dir = Path(config.get("log_dir") or DEFAULT_LOG_DIR)
        self.logs = LogIndex(self.log_dir)
        self._log_frozen = False  # True の間は classify がログ再解析をしない (バッチ用)
        self._db = None
        self._db_lock = threading.RLock()

    # ----- 設定の再読み込み (設定ダイアログから) -----
    def apply_config(self):
        self.aliases_path = Path(self.config.get("aliases_path") or DEFAULT_ALIASES)
        self.aliases = load_aliases(self.aliases_path)
        new_log_dir = Path(self.config.get("log_dir") or DEFAULT_LOG_DIR)
        if new_log_dir != self.log_dir:
            self.log_dir = new_log_dir
            self.logs = LogIndex(self.log_dir)

    def target_dirs(self):
        return [Path(d) for d in self.config.get("target_dirs", []) if d]

    # ----- DB -----
    def db(self) -> sqlite3.Connection:
        if self._db is None:
            self.db_path.parent.mkdir(parents=True, exist_ok=True)
            self._db = sqlite3.connect(str(self.db_path), check_same_thread=False)
            self._db.row_factory = sqlite3.Row
            self._db.executescript(
                """
                CREATE TABLE IF NOT EXISTS photos(
                    id INTEGER PRIMARY KEY,
                    path TEXT UNIQUE NOT NULL,
                    filename TEXT NOT NULL,
                    stem TEXT NOT NULL,
                    shot_time TEXT,
                    account TEXT NOT NULL DEFAULT '_unknown',
                    source TEXT NOT NULL DEFAULT 'unknown',
                    usr_id TEXT,
                    size INTEGER,
                    mtime REAL,
                    width INTEGER,
                    height INTEGER,
                    favorite INTEGER NOT NULL DEFAULT 0,
                    missing INTEGER NOT NULL DEFAULT 0,
                    thumb_key TEXT
                );
                CREATE INDEX IF NOT EXISTS idx_photos_stem ON photos(stem);
                CREATE INDEX IF NOT EXISTS idx_photos_account ON photos(account);
                CREATE INDEX IF NOT EXISTS idx_photos_filename ON photos(filename);
                CREATE TABLE IF NOT EXISTS account_ids(
                    usr_id TEXT PRIMARY KEY,
                    display_name TEXT,
                    account TEXT
                );
                """
            )
            self._db.commit()
        return self._db

    # ----- アカウント判定 (前作 folder_for の移植) -----
    def account_for(self, name: str, usr_id: str) -> str:
        """表示名/usr_ID からアカウント表示名を決める。
        usr_ID が分かれば、表示名が変わっても同じアカウントに追随する。"""
        if usr_id:
            if usr_id in self.aliases:
                account = safe_name(self.aliases[usr_id])
                self._remember_id(usr_id, name, account)
                return account
            known = self._known_account(usr_id)
            if known:
                self._remember_id(usr_id, name, known)
                return known
        account = safe_name(resolve_name(name, self.aliases, self.logs.ids))
        if usr_id:
            self._remember_id(usr_id, name, account)
        return account

    def _known_account(self, usr_id: str):
        try:
            with self._db_lock:
                row = self.db().execute(
                    "SELECT account FROM account_ids WHERE usr_id=?", (usr_id,)).fetchone()
                return row[0] if row else None
        except sqlite3.Error:
            return None

    def _remember_id(self, usr_id: str, name: str, account: str):
        try:
            with self._db_lock:
                self.db().execute(
                    "INSERT INTO account_ids(usr_id, display_name, account) VALUES(?,?,?) "
                    "ON CONFLICT(usr_id) DO UPDATE SET display_name=excluded.display_name",
                    (usr_id, name, account),
                )
                self.db().commit()
        except sqlite3.Error:
            pass

    def _id_for_name(self, display_name: str):
        # 過去に観測した対応 (改名後も旧名から引ける) を優先し、
        # 無ければ最新の usr_ID->表示名 対応を逆引きする
        uid = self.logs.name_to_id.get(display_name)
        if uid:
            return uid
        for uid, name in self.logs.ids.items():
            if name == display_name:
                return uid
        return None

    def classify(self, path: Path) -> dict:
        """{account, source, usr_id, display_name} を返す。
        優先順位: ログ撮影記録 (stem照合) -> ログイン推定 -> _unknown。
        対象ファイル自体は読まない (ファイル名と撮影日時だけを使う)。"""
        if not self._log_frozen:
            self.logs.refresh()
        stem = path.stem
        if stem in self.logs.shots_by_stem:
            name = self.logs.shots_by_stem[stem]
            uid = self._id_for_name(name)
            return {"account": self.account_for(name, uid), "source": "shot",
                    "usr_id": uid, "display_name": name}
        name = self.logs.estimate_by_login(photo_time(path))
        if name:
            uid = self._id_for_name(name)
            return {"account": self.account_for(name, uid), "source": "estimate",
                    "usr_id": uid, "display_name": name}
        return {"account": UNKNOWN, "source": "unknown",
                "usr_id": None, "display_name": None}

    def classify_row(self, row) -> dict:
        """DBの行 (path が残っている) から再判定する。実ファイルが無くてもよい"""
        return self.classify(Path(row["path"]))

    # ----- サムネイル (アプリ側 .thumbs にのみ書く) -----
    def thumb_path_for(self, thumb_key: str) -> Path:
        return self.thumb_dir / (thumb_key + ".jpg")

    @staticmethod
    def make_thumb_key(path: Path) -> str:
        return hashlib.sha256(str(path).encode("utf-8")).hexdigest()[:24]

    def make_thumbnail(self, thumb_key: str, src_path) -> bool:
        """サムネイルを生成して .thumbs に保存する (失敗しても例外にしない)"""
        if Image is None:
            return False
        try:
            self.thumb_dir.mkdir(parents=True, exist_ok=True)
            with Image.open(src_path) as im:
                im.load()
                thumb = im.copy()
            if thumb.mode not in ("RGB", "L"):
                thumb = thumb.convert("RGB")
            thumb.thumbnail((352, 352))
            thumb.save(self.thumb_path_for(thumb_key), "JPEG", quality=82)
            return True
        except Exception:
            return False

    def ensure_thumbnail(self, row) -> Path:
        tp = self.thumb_path_for(row["thumb_key"])
        if not tp.exists() and not row["missing"]:
            self.make_thumbnail(row["thumb_key"], row["path"])
        return tp

    # ----- スキャン -----
    def collect_candidates(self):
        """対象フォルダ群を再帰走査し、VRChat_ で始まる画像を集める (読み取りのみ)"""
        seen = {}
        for base in self.target_dirs():
            if not base.exists():
                continue
            for p in base.rglob("*"):
                try:
                    if not p.is_file():
                        continue
                except OSError:
                    continue
                if p.name.startswith("VRChat_") and p.suffix.lower() in IMAGE_EXTS:
                    seen[str(p)] = p
        return [seen[k] for k in sorted(seen)]

    def _image_size(self, path: Path):
        if Image is None:
            return None, None
        try:
            with Image.open(path) as im:
                return im.size[0], im.size[1]
        except Exception:
            return None, None

    def scan(self) -> dict:
        """対象フォルダを索引する。対象ファイルは一切変更しない。
        戻り値: {found, added, moved, updated, missing, total}"""
        candidates = self.collect_candidates()
        self.logs.refresh()
        self._log_frozen = True
        added = moved = updated = 0
        seen_paths = set()
        self.status.begin_batch(len(candidates))
        try:
            with self._db_lock:
                conn = self.db()
                for path in candidates:
                    seen_paths.add(str(path))
                    single = self.status.begin_item(path.name)
                    try:
                        kind = self._scan_one(conn, path)
                        if kind == "added":
                            added += 1
                            self.status.bump("added")
                        elif kind == "moved":
                            moved += 1
                            self.status.bump("moved")
                        elif kind == "updated":
                            updated += 1
                            self.status.bump("updated")
                    except Exception as e:
                        self.status.bump("failed")
                        self.status.set(last_error=f"{path.name}: {e}")
                    finally:
                        self.status.end_item(path.name, single)
                # 見当たらなかった既存行は「見つからない」にする (行自体は残す)
                missing = 0
                for row in conn.execute("SELECT id, path, missing FROM photos").fetchall():
                    if row["path"] not in seen_paths:
                        if not row["missing"]:
                            missing += 1
                        conn.execute("UPDATE photos SET missing=1 WHERE id=?", (row["id"],))
                conn.commit()
        finally:
            self._log_frozen = False
            self.status.end_batch()
        total = self.stats()["count"]
        log_msg(f"スキャン完了: 対象 {len(candidates)}件 / 新規 {added} / "
                f"付け替え {moved} / 更新 {updated} / 見つからない {missing}")
        return {"found": len(candidates), "added": added, "moved": moved,
                "updated": updated, "missing": missing, "total": total}

    def _scan_one(self, conn, path: Path):
        """1ファイルを索引する。戻り値: added/moved/updated/unchanged。
        呼び出し側で _db_lock を保持していること"""
        st = path.stat()
        size, mtime = st.st_size, st.st_mtime
        row = conn.execute("SELECT * FROM photos WHERE path=?", (str(path),)).fetchone()
        if row is not None:
            if row["missing"]:
                conn.execute("UPDATE photos SET missing=0 WHERE id=?", (row["id"],))
            if row["size"] == size and row["mtime"] == mtime:
                return "unchanged"
            # 内容が変わった (再圧縮など) -> 解像度と判定を取り直す。
            # ただし手動割り当て (source='manual') は再判定で上書きしない
            w, h = self._image_size(path)
            if row["source"] == "manual":
                conn.execute(
                    "UPDATE photos SET size=?, mtime=?, width=?, height=?, shot_time=? "
                    "WHERE id=?",
                    (size, mtime, w, h, shot_time_str(path), row["id"]))
                return "updated"
            info = self.classify(path)
            conn.execute(
                "UPDATE photos SET size=?, mtime=?, width=?, height=?, shot_time=?, "
                "account=?, source=?, usr_id=? WHERE id=?",
                (size, mtime, w, h, shot_time_str(path), info["account"],
                 info["source"], info["usr_id"], row["id"]))
            return "updated"
        # 別パスに同じファイル名+サイズの行があり、元の場所に実体が無ければ付け替える
        twins = conn.execute(
            "SELECT * FROM photos WHERE filename=? AND size=? ORDER BY missing DESC, id",
            (path.name, size)).fetchall()
        for twin in twins:
            if not Path(twin["path"]).exists():
                key = self.make_thumb_key(path)
                conn.execute(
                    "UPDATE photos SET path=?, stem=?, shot_time=?, thumb_key=?, "
                    "missing=0, mtime=? WHERE id=?",
                    (str(path), path.stem, shot_time_str(path), key, mtime, twin["id"]))
                return "moved"
        # 新規登録
        w, h = self._image_size(path)
        info = self.classify(path)
        conn.execute(
            "INSERT INTO photos(path, filename, stem, shot_time, account, source, "
            "usr_id, size, mtime, width, height, favorite, missing, thumb_key) "
            "VALUES(?,?,?,?,?,?,?,?,?,?,?,0,0,?)",
            (str(path), path.name, path.stem, shot_time_str(path), info["account"],
             info["source"], info["usr_id"], size, mtime, w, h,
             self.make_thumb_key(path)))
        return "added"

    # ----- 再判定 -----
    def fix_unknown(self) -> dict:
        """_unknown の写真を、増えたログを使って再判定する"""
        self.logs.refresh()
        self._log_frozen = True
        changed = 0
        try:
            with self._db_lock:
                conn = self.db()
                rows = conn.execute(
                    "SELECT * FROM photos WHERE source='unknown'").fetchall()
                self.status.begin_batch(len(rows))
                for row in rows:
                    single = self.status.begin_item(row["filename"])
                    try:
                        info = self.classify_row(row)
                        if info["source"] != "unknown":
                            conn.execute(
                                "UPDATE photos SET account=?, source=?, usr_id=? WHERE id=?",
                                (info["account"], info["source"], info["usr_id"], row["id"]))
                            changed += 1
                    finally:
                        self.status.end_item(row["filename"], single)
                conn.commit()
        finally:
            self._log_frozen = False
            self.status.end_batch()
        log_msg(f"再判定完了: {changed}件を再分類しました")
        return {"checked": len(rows), "changed": changed}

    # ----- 手動割り当て -----
    @staticmethod
    def _clean_account_name(name) -> str:
        """ユーザーが入力したアカウント名を、自動判定の表示名と同じ規則で整える。
        空になる場合は '' を返す (safe_name と違い _unknown へのフォールバックはしない)"""
        if not name:
            return ""
        return INVALID.sub("_", str(name)).strip(" .")

    def set_account(self, photo_id: int, name: str) -> bool:
        """1枚のアカウントを手動で割り当てる/変更する (source='manual')。
        名前が空なら何もせず False"""
        account = self._clean_account_name(name)
        if not account:
            return False
        with self._db_lock:
            cur = self.db().execute(
                "UPDATE photos SET account=?, source='manual' WHERE id=?",
                (account, photo_id))
            self.db().commit()
            return cur.rowcount > 0

    def assign_unknown_to(self, name: str) -> dict:
        """_unknown (source='unknown' かつ見つかっている) の写真を一括で
        指定アカウントに手動割り当てする。戻り値: {assigned, account}"""
        account = self._clean_account_name(name)
        if not account:
            raise ValueError("アカウント名が空です")
        assigned = 0
        with self._db_lock:
            conn = self.db()
            rows = conn.execute(
                "SELECT id, filename FROM photos "
                "WHERE source='unknown' AND missing=0 ORDER BY id").fetchall()
            self.status.begin_batch(len(rows))
            try:
                for row in rows:
                    single = self.status.begin_item(row["filename"])
                    try:
                        conn.execute(
                            "UPDATE photos SET account=?, source='manual' WHERE id=?",
                            (account, row["id"]))
                        assigned += 1
                    finally:
                        self.status.end_item(row["filename"], single)
                conn.commit()
            finally:
                self.status.end_batch()
        log_msg(f"一括割り当て完了: {assigned}件を「{account}」に手動割り当てしました")
        return {"assigned": assigned, "account": account}

    def clear_manual(self, photo_id: int) -> dict:
        """手動割り当てを取り消し、自動判定に戻す (結果が不明なら _unknown に戻る)。
        戻り値: 再判定結果 {account, source, usr_id, ...}"""
        with self._db_lock:
            row = self.db().execute(
                "SELECT * FROM photos WHERE id=?", (photo_id,)).fetchone()
            if row is None:
                return {}
            info = self.classify_row(row)
            self.db().execute(
                "UPDATE photos SET account=?, source=?, usr_id=? WHERE id=?",
                (info["account"], info["source"], info["usr_id"], photo_id))
            self.db().commit()
            return info

    # ----- 参照 -----
    def get_photo(self, photo_id: int):
        with self._db_lock:
            return self.db().execute(
                "SELECT * FROM photos WHERE id=?", (photo_id,)).fetchone()

    def set_favorite(self, photo_id: int, value: int):
        with self._db_lock:
            self.db().execute("UPDATE photos SET favorite=? WHERE id=?",
                              (value, photo_id))
            self.db().commit()

    def list_photos(self, account=None, query=None, favorites_only=False):
        sql = "SELECT * FROM photos WHERE missing=0"
        args = []
        if account:
            sql += " AND account=?"
            args.append(account)
        if query:
            sql += " AND filename LIKE ?"
            args.append(f"%{query}%")
        if favorites_only:
            sql += " AND favorite=1"
        sql += " ORDER BY shot_time DESC, filename DESC"
        with self._db_lock:
            return self.db().execute(sql, args).fetchall()

    def accounts(self):
        """[(アカウント名, 枚数)] を枚数の多い順に返す (見つからない分は除く)"""
        with self._db_lock:
            rows = self.db().execute(
                "SELECT account, COUNT(*) AS n FROM photos WHERE missing=0 "
                "GROUP BY account ORDER BY n DESC, account").fetchall()
        return [(r["account"], r["n"]) for r in rows]

    def account_names(self):
        """既存のアカウント名の一覧 (_unknown を除く、枚数の多い順)"""
        return [name for name, _ in self.accounts() if name != UNKNOWN]

    def stats(self) -> dict:
        with self._db_lock:
            conn = self.db()
            row = conn.execute(
                "SELECT COUNT(*) AS n, COALESCE(SUM(size),0) AS total FROM photos "
                "WHERE missing=0").fetchone()
            missing = conn.execute(
                "SELECT COUNT(*) AS n FROM photos WHERE missing=1").fetchone()["n"]
            unknown = conn.execute(
                "SELECT COUNT(*) AS n FROM photos WHERE missing=0 AND source='unknown'"
            ).fetchone()["n"]
        return {"count": row["n"], "total_size": row["total"],
                "missing": missing, "unknown": unknown,
                "accounts": self.accounts()}


# ---------- inspect / diagnose ----------
def inspect_photo(viewer: Viewer, path: Path):
    """1枚の判定根拠を表示する"""
    print(f"ファイル: {path}")
    print(f"存在: {path.exists()}")
    print(f"ファイル名 stem: {path.stem}")
    try:
        print(f"撮影日時 (ファイル名から): {shot_time_str(path)}")
    except OSError:
        print("撮影日時 (ファイル名から): 不明")
    viewer.logs.refresh()
    stem = path.stem
    if stem in viewer.logs.shots_by_stem:
        name = viewer.logs.shots_by_stem[stem]
        print(f"ログの撮影記録: ヒット -> {name}")
        # 元の記録 (拡張子つきファイル名) も表示する
        for fname, n in viewer.logs.shots.items():
            if Path(fname).stem == stem:
                print(f"  記録上のファイル名: {fname}")
                break
    else:
        print("ログの撮影記録: なし")
    try:
        est = viewer.logs.estimate_by_login(photo_time(path))
    except OSError:
        est = None
    if est:
        print(f"ログイン履歴からの推定: {est}")
    else:
        print("ログイン履歴からの推定: なし")
    info = viewer.classify(path)
    print(f"最終アカウント: {info['account']} "
          f"(判定: {SOURCE_LABELS.get(info['source'], info['source'])}, "
          f"usr_ID: {info['usr_id'] or 'なし'}, 表示名: {info['display_name'] or 'なし'})")
    if viewer.aliases:
        print(f"aliases: {viewer.aliases}")


def diagnose(viewer: Viewer):
    print(f"=== {APP_NAME} 診断 ===")
    cfg_path = getattr(viewer, "config_path", CONFIG_PATH)
    print(f"設定ファイル: {cfg_path} (存在: {Path(cfg_path).exists()})")
    print(f"DB: {viewer.db_path}")
    dirs = viewer.target_dirs()
    print(f"対象フォルダ: {len(dirs)}件")
    for d in dirs:
        n = 0
        if d.exists():
            n = sum(1 for p in d.rglob("*")
                    if p.is_file() and p.name.startswith("VRChat_")
                    and p.suffix.lower() in IMAGE_EXTS)
        print(f"  - {d} (存在: {d.exists()}, VRChat画像: {n}件)")
    st = viewer.stats()
    print(f"登録済み写真: {st['count']}件 / 見つからない: {st['missing']}件 / "
          f"未判定: {st['unknown']}件")
    print(f"アカウント別: {st['accounts']}")
    print(f"aliases ファイル: {viewer.aliases_path} "
          f"(存在: {viewer.aliases_path.exists()}, {len(viewer.aliases)}件)")
    if Image is None:
        print("Pillow: 未インストール (画像処理はできません)")
    else:
        from PIL import features

        print(f"Pillow: {Image.__version__ if hasattr(Image, '__version__') else 'あり'}"
              f" / WebP対応: {features.check('webp')}")
    print(f"ログフォルダ: {viewer.log_dir} (存在: {viewer.log_dir.exists()})")
    files = sorted(glob.glob(str(viewer.log_dir / "output_log_*.txt")))
    print(f"ログファイル数: {len(files)}")
    if files:
        newest = max(files, key=os.path.getmtime)
        print(f"最新のログ: {newest}")
        viewer.logs.refresh()
        print(f"解析結果: ログイン履歴 {len(viewer.logs.logins)}件 / "
              f"撮影記録 {len(viewer.logs.shots)}件 / ID対応 {len(viewer.logs.ids)}件")
    print(f"サムネイル保存先: {viewer.thumb_dir}")


# ---------- CLI ----------
def build_viewer(args, status=None) -> Viewer:
    config_path = Path(args.config) if getattr(args, "config", None) else CONFIG_PATH
    config = load_config(config_path)
    if getattr(args, "log_dir", None):
        config["log_dir"] = args.log_dir
    if getattr(args, "aliases", None):
        config["aliases_path"] = args.aliases
    if getattr(args, "target", None):
        config["target_dirs"] = list(args.target)
    viewer = Viewer(config, status=status,
                    db_path=Path(args.db) if getattr(args, "db", None) else None,
                    thumb_dir=Path(args.thumbs) if getattr(args, "thumbs", None) else None)
    viewer.config_path = config_path
    return viewer


def main(argv=None):
    parser = argparse.ArgumentParser(description=APP_NAME)
    parser.add_argument("--config", help="設定ファイルのパス")
    parser.add_argument("--log-dir", help="VRChatログフォルダ")
    parser.add_argument("--aliases", help="aliases.txt のパス")
    parser.add_argument("--target", action="append",
                        help="対象フォルダ (複数指定可。設定ファイルより優先)")
    parser.add_argument("--db", help="DBファイルのパス (テスト用)")
    parser.add_argument("--thumbs", help="サムネイル保存先 (テスト用)")
    sub = parser.add_subparsers(dest="cmd")
    sub.add_parser("gui", help="GUIを開く (既定)")
    sub.add_parser("scan", help="索引を更新する")
    p_inspect = sub.add_parser("inspect", help="1枚の判定根拠を表示")
    p_inspect.add_argument("file")
    sub.add_parser("fix-unknown", help="_unknown を再判定")
    sub.add_parser("diagnose", help="環境診断")
    args = parser.parse_args(argv)

    viewer = build_viewer(args)
    cmd = args.cmd or "gui"
    if cmd == "scan":
        result = viewer.scan()
        print(f"スキャン結果: {result}")
        return 0
    if cmd == "inspect":
        inspect_photo(viewer, Path(args.file))
        return 0
    if cmd == "fix-unknown":
        result = viewer.fix_unknown()
        print(f"再判定結果: {result}")
        return 0
    if cmd == "diagnose":
        diagnose(viewer)
        return 0
    # gui
    run_gui(viewer)
    return 0


# ---------- GUI (tkinter 専用ウィンドウ) ----------
# ダークテーマの配色 (前作と同一)
UI_BG = "#1f2126"        # 全体背景
UI_PANEL = "#2a2d34"     # パネル背景
UI_PANEL_HI = "#3a3f4a"  # ホバー / ボタン
UI_FIELD = "#26282e"     # 入力欄
UI_TEXT = "#e8e9eb"      # 文字
UI_MUTED = "#9aa0a8"     # 補助文字
UI_ACCENT = "#35b6c9"    # アクセント (ティール)
UI_ACCENT_TEXT = "#0b2226"
UI_STAR = "#ffd94d"      # お気に入りの星
PAGE_SIZE = 120          # 一覧の段階表示 (1回に描画する件数)
GRID_COLS = 5            # サムネイルの列数
THUMB_BOX = (176, 176)   # グリッド表示用サムネイルの最大サイズ


def open_file(path):
    """ファイルを関連付けで開く"""
    if os.name == "nt":
        os.startfile(str(path))  # noqa: S606 (Windows のみ)
    else:
        subprocess.run(["xdg-open", str(path)], check=False)


def reveal_in_folder(path):
    """エクスプローラでファイルを選択状態で開く"""
    if os.name == "nt":
        subprocess.run(["explorer", f"/select,{path}"], check=False)
    else:
        open_file(Path(path).parent)


def run_gui(viewer: Viewer):
    import tkinter as tk
    from tkinter import filedialog, messagebox, ttk

    from PIL import ImageTk

    if Image is None:
        raise SystemExit("Pillow がインストールされていません")

    root = tk.Tk()
    root.title(f"{APP_NAME} - VRCPhotoStacker の写真を撮影アカウント別に")
    root.geometry("1080x720")
    root.configure(bg=UI_BG)

    # ウィンドウアイコン (stacker_viewer.ico があれば使う。失敗しても起動は続ける)
    icon_path = find_icon_path()

    def apply_icon(win):
        if icon_path is None:
            return
        try:
            win.iconbitmap(str(icon_path))
        except Exception:
            pass

    apply_icon(root)

    # フォント (Yu Gothic UI / Meiryo UI があれば使う)
    FONT = None
    try:
        from tkinter import font as tkfont

        families = tkfont.families(root)
        for cand in ("Yu Gothic UI", "Meiryo UI", "Yu Gothic", "Meiryo"):
            if cand in families:
                FONT = cand
                break
    except Exception:
        FONT = None

    def fnt(size, weight="normal"):
        base = FONT or "TkDefaultFont"
        return (base, size, weight) if weight != "normal" else (base, size)

    if FONT:
        root.option_add("*Font", (FONT, 10))

    # --- ダークテーマ (ttk clam ベース) ---
    style = ttk.Style(root)
    try:
        style.theme_use("clam")
    except tk.TclError:
        pass
    style.configure(".", background=UI_BG, foreground=UI_TEXT)
    if FONT:
        style.configure(".", font=(FONT, 10))
    style.configure("TFrame", background=UI_BG)
    style.configure("Panel.TFrame", background=UI_PANEL)
    style.configure("Card.TFrame", background=UI_PANEL)
    style.configure("TLabel", background=UI_BG, foreground=UI_TEXT)
    style.configure("Panel.TLabel", background=UI_PANEL, foreground=UI_TEXT)
    style.configure("Muted.TLabel", background=UI_BG, foreground=UI_MUTED)
    style.configure("PanelMuted.TLabel", background=UI_PANEL, foreground=UI_MUTED)
    style.configure("Title.TLabel", background=UI_BG, foreground=UI_TEXT,
                    font=fnt(17, "bold"))
    style.configure("SubTitle.TLabel", background=UI_BG, foreground=UI_MUTED,
                    font=fnt(9))
    style.configure("CardValue.TLabel", background=UI_PANEL, foreground=UI_TEXT,
                    font=fnt(12, "bold"))
    style.configure("CardCap.TLabel", background=UI_PANEL, foreground=UI_MUTED,
                    font=fnt(8))
    style.configure("Date.TLabel", background=UI_BG, foreground=UI_TEXT,
                    font=fnt(11, "bold"))
    style.configure("Status.TLabel", background=UI_PANEL, foreground=UI_MUTED,
                    font=fnt(9))
    style.configure("TButton", background=UI_PANEL_HI, foreground=UI_TEXT,
                    bordercolor="#141519", lightcolor=UI_PANEL_HI,
                    darkcolor="#141519", padding=(10, 5), focuscolor=UI_PANEL_HI)
    style.map("TButton",
              background=[("active", "#495060"), ("pressed", "#2c2f36")],
              foreground=[("disabled", UI_MUTED)])
    style.configure("Accent.TButton", background=UI_ACCENT,
                    foreground=UI_ACCENT_TEXT, font=fnt(10, "bold"))
    style.map("Accent.TButton",
              background=[("active", "#5cc9db"), ("pressed", "#2a9db0")],
              foreground=[("disabled", UI_MUTED)])
    style.configure("Panel.TCheckbutton", background=UI_PANEL, foreground=UI_TEXT,
                    focuscolor=UI_PANEL)
    style.map("Panel.TCheckbutton",
              background=[("active", UI_PANEL)],
              foreground=[("disabled", UI_MUTED)],
              indicatorbackground=[("selected", UI_ACCENT)],
              indicatorforeground=[("selected", UI_ACCENT_TEXT)])
    style.configure("TEntry", fieldbackground=UI_FIELD, foreground=UI_TEXT,
                    bordercolor="#141519", lightcolor=UI_FIELD,
                    darkcolor="#141519", insertcolor=UI_TEXT, padding=4)
    style.configure("TCombobox", fieldbackground=UI_FIELD, background=UI_PANEL_HI,
                    foreground=UI_TEXT, bordercolor="#141519",
                    arrowcolor=UI_TEXT, padding=4)
    style.map("TCombobox",
              fieldbackground=[("readonly", UI_FIELD)],
              foreground=[("readonly", UI_TEXT)])
    style.configure("Vertical.TScrollbar", background=UI_PANEL_HI,
                    troughcolor=UI_BG, bordercolor=UI_BG, arrowcolor=UI_MUTED,
                    lightcolor=UI_PANEL_HI, darkcolor=UI_PANEL_HI)
    style.map("Vertical.TScrollbar", background=[("active", "#495060")])
    style.configure("Accent.Horizontal.TProgressbar",
                    troughcolor=UI_FIELD, background=UI_ACCENT,
                    bordercolor="#141519", lightcolor=UI_ACCENT,
                    darkcolor=UI_ACCENT, thickness=10)
    root.option_add("*TCombobox*Listbox.background", UI_FIELD)
    root.option_add("*TCombobox*Listbox.foreground", UI_TEXT)
    root.option_add("*TCombobox*Listbox.selectBackground", UI_ACCENT)
    root.option_add("*TCombobox*Listbox.selectForeground", UI_ACCENT_TEXT)

    def fmt_size(n):
        n = float(n or 0)
        for unit in ("B", "KB", "MB", "GB"):
            if n < 1024:
                return f"{n:.0f}{unit}" if unit == "B" else f"{n:.1f}{unit}"
            n /= 1024
        return f"{n:.1f}TB"

    # --- ヘッダー (タイトル + 統計カード + アカウント別サマリ) ---
    header = ttk.Frame(root)
    header.pack(fill="x", padx=14, pady=(12, 4))
    title_box = ttk.Frame(header)
    title_box.pack(side="left")
    ttk.Label(title_box, text=APP_NAME, style="Title.TLabel").pack(anchor="w")
    ttk.Label(title_box, text="VRCPhotoStacker の写真を「撮ったときのアカウント」別に表示",
              style="SubTitle.TLabel").pack(anchor="w")

    stat_count_var = tk.StringVar(value="-")
    stat_size_var = tk.StringVar(value="-")
    stat_unknown_var = tk.StringVar(value="-")
    cards = ttk.Frame(header)
    cards.pack(side="right")
    for cap, var in (("写真", stat_count_var), ("合計サイズ", stat_size_var),
                     ("未判定", stat_unknown_var)):
        card = ttk.Frame(cards, style="Card.TFrame", padding=(12, 6))
        card.pack(side="left", padx=4)
        ttk.Label(card, text=cap, style="CardCap.TLabel").pack(anchor="w")
        ttk.Label(card, textvariable=var, style="CardValue.TLabel").pack(anchor="w")

    account_summary_var = tk.StringVar(value="")
    ttk.Label(root, textvariable=account_summary_var, style="Muted.TLabel").pack(
        fill="x", padx=16, pady=(2, 0))

    def refresh_stats():
        st = viewer.stats()
        stat_count_var.set(f"{st['count']} 枚")
        stat_size_var.set(fmt_size(st["total_size"]))
        stat_unknown_var.set(f"{st['unknown']} 枚")
        parts = [f"{name}: {n}枚" for name, n in st["accounts"]]
        if st["missing"]:
            parts.append(f"見つからない: {st['missing']}枚")
        account_summary_var.set("　/　".join(parts))

    # --- ツールバー ---
    toolbar = ttk.Frame(root, style="Panel.TFrame", padding=(10, 8))
    toolbar.pack(fill="x", padx=14, pady=(6, 8))
    ttk.Button(toolbar, text="再スキャン", style="Accent.TButton",
               command=lambda: do_scan()).pack(side="left")
    ttk.Button(toolbar, text="_unknown を再判定",
               command=lambda: do_fix()).pack(side="left", padx=(8, 0))
    ttk.Button(toolbar, text="_unknownを一括割り当て",
               command=lambda: open_assign_unknown()).pack(side="left", padx=(8, 0))
    fav_only_var = tk.BooleanVar(value=False)
    ttk.Checkbutton(toolbar, text="お気に入りのみ", variable=fav_only_var,
                    command=lambda: refresh(keep_scroll=False),
                    style="Panel.TCheckbutton").pack(side="left", padx=(16, 0))
    ttk.Button(toolbar, text="対象フォルダ設定",
               command=lambda: open_settings()).pack(side="left", padx=(16, 0))

    right_bar = ttk.Frame(toolbar, style="Panel.TFrame")
    right_bar.pack(side="right")
    ttk.Label(right_bar, text="アカウント", style="PanelMuted.TLabel").pack(side="left")
    account_var = tk.StringVar(value="すべて")
    account_box = ttk.Combobox(right_bar, textvariable=account_var, state="readonly", width=16)
    account_box.pack(side="left", padx=(4, 12))
    ttk.Label(right_bar, text="検索", style="PanelMuted.TLabel").pack(side="left")
    search_var = tk.StringVar()
    search_entry = ttk.Entry(right_bar, textvariable=search_var, width=22)
    search_entry.pack(side="left", padx=4)
    ttk.Button(right_bar, text="検索", command=lambda: refresh(keep_scroll=False)).pack(side="left")

    # --- サムネイル一覧 ---
    container = ttk.Frame(root)
    container.pack(fill="both", expand=True, padx=14, pady=(0, 6))
    canvas = tk.Canvas(container, bg=UI_BG, highlightthickness=0, bd=0)

    state = {
        "rows": [], "shown": 0, "last_date": None, "grid": None,
        "col": 0, "token": 0, "cells": {},
    }

    def on_scroll_set(first, last):
        scrollbar.set(first, last)
        try:
            if float(last) >= 0.995 and state["shown"] < len(state["rows"]):
                render_page()
        except (TypeError, ValueError):
            pass

    scrollbar = ttk.Scrollbar(container, orient="vertical", command=canvas.yview)
    canvas.configure(yscrollcommand=on_scroll_set)
    scrollbar.pack(side="right", fill="y")
    canvas.pack(side="left", fill="both", expand=True)
    inner = ttk.Frame(canvas)
    win = canvas.create_window((0, 0), window=inner, anchor="nw")
    inner.bind("<Configure>", lambda e: canvas.configure(scrollregion=canvas.bbox("all")))
    canvas.bind("<Configure>", lambda e: canvas.itemconfigure(win, width=e.width))
    canvas.bind_all("<MouseWheel>", lambda e: canvas.yview_scroll(int(-e.delta / 120), "units"))
    canvas.bind_all("<Button-4>", lambda e: canvas.yview_scroll(-3, "units"))
    canvas.bind_all("<Button-5>", lambda e: canvas.yview_scroll(3, "units"))

    # --- もっと表示バー ---
    more_bar = ttk.Frame(root)
    more_bar.pack(fill="x", padx=14, pady=(0, 6))
    count_var = tk.StringVar(value="")
    ttk.Label(more_bar, textvariable=count_var, style="Muted.TLabel").pack(side="left")
    more_btn = ttk.Button(more_bar, text="もっと表示", command=lambda: render_page())
    more_btn.pack(side="right")

    def update_more_bar():
        total = len(state["rows"])
        count_var.set(f"{state['shown']} / {total} 件を表示中")
        if state["shown"] < total:
            more_btn.configure(state="normal",
                               text=f"もっと表示 (残り {total - state['shown']} 件)")
        else:
            more_btn.configure(state="disabled", text="すべて表示済み")

    # --- サムネイルの非同期読み込み ---
    job_queue = queue.Queue()

    def thumb_worker():
        while True:
            item = job_queue.get()
            if item is None:
                return
            token, row = item
            pil_img = None
            try:
                tp = viewer.ensure_thumbnail(row)
                if tp.exists():
                    with Image.open(tp) as im:
                        im.load()
                        pil_img = im.copy()
                        pil_img.thumbnail(THUMB_BOX)
            except Exception:
                pil_img = None
            try:
                root.after(0, _apply_thumb, token, row["id"], pil_img)
            except RuntimeError:
                return

    threading.Thread(target=thumb_worker, daemon=True).start()

    def _apply_thumb(token, photo_id, pil_img):
        if token != state["token"]:
            return  # 古い refresh の結果は捨てる
        cell = state["cells"].get(photo_id)
        if cell is None or pil_img is None:
            return
        try:
            photo_img = ImageTk.PhotoImage(pil_img)
        except Exception:
            return
        cell["img"] = photo_img  # PhotoImage の参照保持
        try:
            cell["img_lbl"].configure(image=photo_img, text="")
        except tk.TclError:
            pass

    def set_cell_bg(cell, color):
        for w in cell["paint"]:
            try:
                w.configure(bg=color)
            except tk.TclError:
                pass

    def make_cell(row):
        grid = state["grid"]
        cell_frame = tk.Frame(grid, bg=UI_PANEL, padx=6, pady=6,
                              highlightbackground="#3a3e47", highlightthickness=1)
        cell_frame.grid(row=state["col"] // GRID_COLS, column=state["col"] % GRID_COLS,
                        padx=4, pady=4, sticky="n")
        img_holder = tk.Frame(cell_frame, bg=UI_PANEL,
                              width=THUMB_BOX[0], height=THUMB_BOX[1])
        img_holder.pack()
        img_holder.pack_propagate(False)
        img_lbl = tk.Label(img_holder, bg=UI_PANEL, fg=UI_MUTED, text="読み込み中",
                           font=fnt(9))
        img_lbl.pack(fill="both", expand=True)
        name_row = tk.Frame(cell_frame, bg=UI_PANEL)
        name_row.pack(fill="x", pady=(4, 0))
        star_lbl = tk.Label(name_row, bg=UI_PANEL, fg=UI_STAR, width=2,
                            text="★" if row["favorite"] else "", font=fnt(10))
        star_lbl.pack(side="left", anchor="n")
        name_lbl = tk.Label(name_row, bg=UI_PANEL, fg=UI_MUTED,
                            text=row["filename"], wraplength=160,
                            justify="left", font=fnt(8))
        name_lbl.pack(side="left", anchor="n")
        cell = {"frame": cell_frame, "img_lbl": img_lbl, "star_lbl": star_lbl,
                "img": None,
                "paint": [cell_frame, img_holder, img_lbl, name_row, star_lbl, name_lbl]}
        state["cells"][row["id"]] = cell
        for w in cell["paint"]:
            w.bind("<Button-1>", lambda e, r=row: open_detail(r))
            w.bind("<Enter>", lambda e, c=cell: set_cell_bg(c, UI_PANEL_HI))
            w.bind("<Leave>", lambda e, c=cell: set_cell_bg(c, UI_PANEL))
        return cell

    def render_page():
        rows = state["rows"]
        end = min(len(rows), state["shown"] + PAGE_SIZE)
        for row in rows[state["shown"]:end]:
            date_label = (row["shot_time"] or "")[:10] or "日付不明"
            if date_label != state["last_date"]:
                state["last_date"] = date_label
                ttk.Label(inner, text=date_label, style="Date.TLabel").pack(
                    anchor="w", pady=(12, 4), padx=2)
                state["grid"] = tk.Frame(inner, bg=UI_BG)
                state["grid"].pack(anchor="w")
                state["col"] = 0
            make_cell(row)
            state["col"] += 1
            job_queue.put((state["token"], row))
        state["shown"] = end
        update_more_bar()

    def refresh_accounts():
        accounts = ["すべて"] + [name for name, _ in viewer.accounts()]
        account_box["values"] = accounts
        if account_var.get() not in accounts:
            account_var.set("すべて")

    def refresh(keep_scroll=True):
        refresh_accounts()
        refresh_stats()
        y = 0.0
        if keep_scroll:
            try:
                y = canvas.yview()[0]
            except Exception:
                y = 0.0
        state["token"] += 1
        for w in inner.winfo_children():
            w.destroy()
        state["cells"] = {}
        state["last_date"] = None
        state["grid"] = None
        state["col"] = 0
        state["shown"] = 0
        account = None if account_var.get() == "すべて" else account_var.get()
        state["rows"] = viewer.list_photos(
            account=account, query=search_var.get().strip() or None,
            favorites_only=fav_only_var.get())
        if not state["rows"]:
            if viewer.target_dirs():
                msg = "写真がありません。「再スキャン」ボタンで写真を索引してください。"
            else:
                msg = ("対象フォルダが未設定です。「対象フォルダ設定」から "
                       "VRCPhotoStacker の保存先フォルダを追加してください。")
            ttk.Label(inner, text=msg, style="Muted.TLabel").pack(anchor="w", pady=10)
            update_more_bar()
        else:
            render_page()
        if keep_scroll and y:
            root.after_idle(lambda: canvas.yview_moveto(y))

    def update_cell_star(photo_id, favorite):
        """お気に入り切替時の差分更新 (グリッド全体を再描画しない)"""
        cell = state["cells"].get(photo_id)
        if cell is not None:
            try:
                cell["star_lbl"].configure(text="★" if favorite else "")
            except tk.TclError:
                pass

    # --- 詳細ウィンドウ ---
    def open_detail(row):
        row_id = row["id"]
        win2 = tk.Toplevel(root)
        apply_icon(win2)
        win2.title(row["filename"])
        win2.configure(bg=UI_BG)
        loading = ttk.Label(win2, text="読み込み中...", style="Muted.TLabel")
        loading.pack(padx=16, pady=16)
        size_text = (f"{row['width']}x{row['height']}"
                     if row["width"] and row["height"] else "不明")
        info = (
            f"アカウント: {row['account']} / 撮影日時: {row['shot_time'] or '不明'}\n"
            f"判定方法: {SOURCE_LABELS.get(row['source'], row['source'])}"
            f" / usr_ID: {row['usr_id'] or 'なし'}\n"
            f"解像度: {size_text} / ファイルサイズ: {fmt_size(row['size'])}\n"
            f"パス: {row['path']}")
        info_lbl = ttk.Label(win2, text=info, justify="left")
        info_lbl.pack(anchor="w", padx=10)
        btns = ttk.Frame(win2)
        btns.pack(fill="x", padx=10, pady=10)
        fav_var = tk.StringVar(
            value="★ お気に入り解除" if row["favorite"] else "☆ お気に入りに追加")

        def toggle_fav():
            cur = viewer.get_photo(row_id)
            new = 0 if (cur and cur["favorite"]) else 1
            viewer.set_favorite(row_id, new)
            fav_var.set("★ お気に入り解除" if new else "☆ お気に入りに追加")
            update_cell_star(row_id, new)

        ttk.Button(btns, textvariable=fav_var, command=toggle_fav).pack(side="left")

        def do_open_file():
            try:
                open_file(row["path"])
            except Exception as e:
                messagebox.showerror("エラー", f"ファイルを開けません: {e}", parent=win2)

        def do_reveal():
            try:
                reveal_in_folder(row["path"])
            except Exception as e:
                messagebox.showerror("エラー", f"フォルダを開けません: {e}", parent=win2)

        ttk.Button(btns, text="ファイルを開く", command=do_open_file).pack(
            side="left", padx=6)
        ttk.Button(btns, text="保存フォルダを開く", command=do_reveal).pack(side="left")

        # --- アカウントの手動割り当て・変更 ---
        acct_frame = ttk.Frame(win2)
        acct_frame.pack(fill="x", padx=10, pady=(0, 10))
        ttk.Label(acct_frame, text="アカウント", style="Muted.TLabel").pack(side="left")
        acct_var = tk.StringVar(value=row["account"])
        acct_box = ttk.Combobox(acct_frame, textvariable=acct_var, width=24,
                                values=viewer.account_names())
        acct_box.pack(side="left", padx=(6, 0))

        def reload_info():
            fresh = viewer.get_photo(row_id)
            if fresh is None:
                return
            size_text2 = (f"{fresh['width']}x{fresh['height']}"
                          if fresh["width"] and fresh["height"] else "不明")
            info_lbl.configure(text=(
                f"アカウント: {fresh['account']} / "
                f"撮影日時: {fresh['shot_time'] or '不明'}\n"
                f"判定方法: {SOURCE_LABELS.get(fresh['source'], fresh['source'])}"
                f" / usr_ID: {fresh['usr_id'] or 'なし'}\n"
                f"解像度: {size_text2} / ファイルサイズ: {fmt_size(fresh['size'])}\n"
                f"パス: {fresh['path']}"))
            acct_var.set(fresh["account"])
            acct_box["values"] = viewer.account_names()
            clear_btn.configure(
                state="normal" if fresh["source"] == "manual" else "disabled")

        def save_account():
            name = acct_var.get().strip()
            if not name:
                messagebox.showerror("エラー", "アカウント名を入力してください",
                                     parent=win2)
                return
            if viewer.set_account(row_id, name):
                reload_info()
                refresh()
            else:
                messagebox.showerror("エラー", "アカウント名が不正です", parent=win2)

        ttk.Button(acct_frame, text="アカウントを変更", command=save_account).pack(
            side="left", padx=(6, 0))

        def do_clear_manual():
            viewer.clear_manual(row_id)
            reload_info()
            refresh()

        clear_btn = ttk.Button(acct_frame, text="手動割り当てを取り消して再判定",
                               command=do_clear_manual)
        clear_btn.pack(side="left", padx=(6, 0))
        clear_btn.configure(
            state="normal" if row["source"] == "manual" else "disabled")

        def load_image():
            try:
                with Image.open(row["path"]) as im:
                    im.load()
                    big = im.copy()
                big.thumbnail((880, 560))
            except Exception as e:
                root.after(0, _detail_failed, str(e))
                return
            root.after(0, _detail_show, big)

        def _detail_failed(msg):
            if not win2.winfo_exists():
                return
            loading.destroy()
            messagebox.showerror("エラー", f"画像を開けません: {msg}", parent=win2)
            win2.destroy()

        def _detail_show(big):
            if not win2.winfo_exists():
                return
            loading.destroy()
            img_ref = ImageTk.PhotoImage(big)
            lbl = tk.Label(win2, image=img_ref, bg=UI_BG)
            lbl.image = img_ref
            lbl.pack(padx=10, pady=(10, 4), before=info_lbl)

        threading.Thread(target=load_image, daemon=True).start()

    # --- スキャン / 再判定 ---
    def do_scan():
        def job():
            viewer.scan()
            root.after(0, refresh)
        threading.Thread(target=job, daemon=True).start()

    def do_fix():
        def job():
            viewer.fix_unknown()
            root.after(0, refresh)
        threading.Thread(target=job, daemon=True).start()

    # --- _unknown の一括割り当てダイアログ ---
    def open_assign_unknown():
        count = viewer.stats()["unknown"]
        if count == 0:
            messagebox.showinfo(APP_NAME, "_unknown の写真はありません", parent=root)
            return
        win4 = tk.Toplevel(root)
        apply_icon(win4)
        win4.title("_unknownを一括割り当て")
        win4.configure(bg=UI_BG)
        ttk.Label(win4, text=f"現在 _unknown の写真は {count} 枚です。",
                  style="Muted.TLabel").pack(anchor="w", padx=12, pady=(12, 4))
        ttk.Label(win4, text="割り当て先のアカウント名 (一覧から選択、または自由入力)",
                  style="Muted.TLabel").pack(anchor="w", padx=12, pady=(4, 4))
        name_var = tk.StringVar()
        combo = ttk.Combobox(win4, textvariable=name_var, width=32,
                             values=viewer.account_names())
        combo.pack(anchor="w", padx=12)
        btns4 = ttk.Frame(win4)
        btns4.pack(fill="x", padx=12, pady=12)

        def do_assign():
            name = name_var.get().strip()
            if not name:
                messagebox.showerror("エラー", "アカウント名を入力してください",
                                     parent=win4)
                return
            if not messagebox.askyesno(
                    "確認",
                    f"{count} 枚の _unknown を「{name}」に割り当てます。\n"
                    "よろしいですか？", parent=win4):
                return
            win4.destroy()

            def job():
                try:
                    result = viewer.assign_unknown_to(name)
                except Exception as e:
                    msg = str(e)
                    root.after(0, lambda: messagebox.showerror(
                        "エラー", f"一括割り当てに失敗しました: {msg}", parent=root))
                    return

                def done():
                    refresh()
                    messagebox.showinfo(
                        APP_NAME,
                        f"{result['assigned']} 枚を「{result['account']}」に"
                        "割り当てました", parent=root)
                root.after(0, done)
            threading.Thread(target=job, daemon=True).start()

        ttk.Button(btns4, text="割り当て", style="Accent.TButton",
                   command=do_assign).pack(side="right")
        ttk.Button(btns4, text="キャンセル", command=win4.destroy).pack(
            side="right", padx=(0, 8))

    # --- 対象フォルダ設定ダイアログ ---
    def open_settings():
        win3 = tk.Toplevel(root)
        apply_icon(win3)
        win3.title("対象フォルダ設定")
        win3.configure(bg=UI_BG)
        win3.geometry("640x420")
        ttk.Label(win3, text="VRCPhotoStacker の保存先フォルダ (複数可)。"
                             "配下の年月フォルダ (2025-11 など) は自動でたどります",
                  style="Muted.TLabel").pack(anchor="w", padx=12, pady=(12, 4))
        list_frame = ttk.Frame(win3)
        list_frame.pack(fill="both", expand=True, padx=12)
        dir_list = tk.Listbox(list_frame, bg=UI_FIELD, fg=UI_TEXT,
                              selectbackground=UI_ACCENT, selectforeground=UI_ACCENT_TEXT,
                              highlightthickness=0, bd=0)
        dir_list.pack(side="left", fill="both", expand=True)
        for d in viewer.config.get("target_dirs", []):
            dir_list.insert("end", d)
        btn_col = ttk.Frame(list_frame)
        btn_col.pack(side="left", fill="y", padx=(8, 0))

        def add_dir():
            d = filedialog.askdirectory(parent=win3, title="対象フォルダを追加")
            if d:
                dir_list.insert("end", d)

        def change_dir():
            sel = dir_list.curselection()
            if not sel:
                return
            d = filedialog.askdirectory(parent=win3, title="対象フォルダを変更")
            if d:
                dir_list.delete(sel[0])
                dir_list.insert(sel[0], d)
                dir_list.selection_set(sel[0])

        def remove_dir():
            sel = dir_list.curselection()
            if sel:
                dir_list.delete(sel[0])

        ttk.Button(btn_col, text="追加…", command=add_dir).pack(fill="x", pady=(0, 6))
        ttk.Button(btn_col, text="変更…", command=change_dir).pack(fill="x", pady=(0, 6))
        ttk.Button(btn_col, text="削除", command=remove_dir).pack(fill="x")

        ttk.Label(win3, text="VRChatログフォルダ", style="Muted.TLabel").pack(
            anchor="w", padx=12, pady=(10, 4))
        log_row = ttk.Frame(win3)
        log_row.pack(fill="x", padx=12)
        log_var = tk.StringVar(value=str(viewer.config.get("log_dir", "")))
        ttk.Entry(log_row, textvariable=log_var).pack(side="left", fill="x", expand=True)
        ttk.Button(log_row, text="参照…",
                   command=lambda: (lambda d: d and log_var.set(d))(
                       filedialog.askdirectory(parent=win3,
                                               title="ログフォルダを選択"))
                   ).pack(side="left", padx=(6, 0))

        ttk.Label(win3, text="aliases.txt のパス", style="Muted.TLabel").pack(
            anchor="w", padx=12, pady=(10, 4))
        alias_row = ttk.Frame(win3)
        alias_row.pack(fill="x", padx=12)
        alias_var = tk.StringVar(value=str(viewer.config.get("aliases_path", "")))
        ttk.Entry(alias_row, textvariable=alias_var).pack(
            side="left", fill="x", expand=True)
        ttk.Button(alias_row, text="参照…",
                   command=lambda: (lambda f: f and alias_var.set(f))(
                       filedialog.askopenfilename(parent=win3,
                                                  title="aliases.txt を選択"))
                   ).pack(side="left", padx=(6, 0))

        btns3 = ttk.Frame(win3)
        btns3.pack(fill="x", padx=12, pady=12)

        def save_and_close():
            viewer.config["target_dirs"] = list(dir_list.get(0, "end"))
            viewer.config["log_dir"] = log_var.get().strip()
            viewer.config["aliases_path"] = alias_var.get().strip()
            save_config(viewer.config, viewer.config_path)
            viewer.apply_config()
            win3.destroy()
            do_scan()

        ttk.Button(btns3, text="保存して再スキャン", style="Accent.TButton",
                   command=save_and_close).pack(side="right")
        ttk.Button(btns3, text="キャンセル", command=win3.destroy).pack(
            side="right", padx=(0, 8))

    account_box.bind("<<ComboboxSelected>>", lambda e: refresh(keep_scroll=False))
    search_entry.bind("<Return>", lambda e: refresh(keep_scroll=False))

    # --- ステータスバー (進捗ゲージ + ステータステキスト) ---
    status_var = tk.StringVar(value="")
    progress_var = tk.StringVar(value="待機中")
    status_bar = ttk.Frame(root, style="Panel.TFrame", padding=(10, 5))
    status_bar.pack(fill="x", side="bottom")
    prog_row = ttk.Frame(status_bar, style="Panel.TFrame")
    prog_row.pack(fill="x", pady=(0, 3))
    progress_bar = ttk.Progressbar(prog_row, mode="determinate",
                                   style="Accent.Horizontal.TProgressbar",
                                   length=280, maximum=1, value=0)
    progress_bar.pack(side="left")
    ttk.Label(prog_row, textvariable=progress_var, style="Status.TLabel",
              anchor="w").pack(side="left", padx=(8, 0))
    ttk.Label(status_bar, textvariable=status_var, style="Status.TLabel",
              anchor="w").pack(fill="x")

    def poll_status():
        s = viewer.status.snapshot()
        parts = []
        files = s.get("current_files") or []
        if s["batch_active"] and files:
            parts.append(f"処理中: {files[0]}")
        parts.append(f"新規 {s['added']} / 付け替え {s['moved']} / "
                     f"更新 {s['updated']} / 失敗 {s['failed']}")
        if s["last_error"]:
            parts.append(f"直近のエラー: {s['last_error']}")
        status_var.set(" | ".join(parts))
        if s["batch_active"] and s["total"] > 0:
            progress_bar.configure(maximum=s["total"], value=s["processed"])
            text = (f"残り {s['remaining']}枚"
                    f"（{s['processed']} / {s['total']}枚 処理済み）")
            if s.get("eta_seconds") is not None:
                text += f"・{format_eta(s['eta_seconds'])}"
            progress_var.set(text)
        elif s["recently_finished"] and s["total"] > 0:
            progress_bar.configure(maximum=s["total"], value=s["total"])
            progress_var.set(f"完了（{s['total']}枚 処理済み）")
        else:
            progress_bar.configure(maximum=1, value=0)
            progress_var.set("待機中")
        root.after(700, poll_status)

    def on_close():
        job_queue.put(None)
        root.destroy()

    root.protocol("WM_DELETE_WINDOW", on_close)
    refresh(keep_scroll=False)
    poll_status()
    # 起動時に差分スキャンを背景で実行する
    do_scan()
    root.mainloop()


if __name__ == "__main__":
    if sys.stdout is None:  # pythonw (ウィンドウなし) のときは表示先をログへ
        try:
            _lp = SCRIPT_DIR / "stacker_viewer.log"
            if _lp.exists() and _lp.stat().st_size > 5_000_000:
                _lp.unlink()
            sys.stdout = sys.stderr = open(_lp, "a", encoding="utf-8", buffering=1)
            print(f"--- 起動 {datetime.now():%Y-%m-%d %H:%M:%S} ---")
        except OSError:
            pass
    main()
