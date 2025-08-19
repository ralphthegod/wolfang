import json
from pathlib import Path


def prepare_dict(src: str):
    """
    Loads and parses a configuration from a file or dictionary.
    Args:
        src (str or dict): Path to a JSON file containing the game configuration,
            or a dictionary with the configuration.
    Returns:
        dict: The parsed world configuration as a dictionary.
    Raises:
        ValueError: If the file cannot be decoded with supported encodings.
    Notes:
        - Tries multiple encodings to read the file: 'utf-8-sig', 'utf-16-le', 'utf-16-be', 'utf-8'.
        - Strips BOM if present before loading JSON.
    """
    if isinstance(src, dict):
        return src
    raw = Path(src).read_bytes()
    for enc in ("utf-8-sig", "utf-16-le", "utf-16-be", "utf-8"):
        try:
            txt = raw.decode(enc)
            return json.loads(txt.lstrip("\ufeff"))
        except Exception:
            pass
    raise ValueError(f"Cannot decode {src!r}")