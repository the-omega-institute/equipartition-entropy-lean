import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest


BUILD = Path(__file__).resolve().parents[2] / "build.sh"


class BuildEntryTest(unittest.TestCase):
    def run_build(self, fail_build=0, fail_audit=0):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            shutil.copy2(BUILD, root / "build.sh")
            lake = root / "lake"
            lake.write_text(
                "#!/bin/sh\n"
                'printf "%s\\n" "$*" >> commands\n'
                'case "$1" in\n'
                '    --no-cache) echo build; exit "$FAIL_BUILD" ;;\n'
                '    env) echo audit >&2; exit "$FAIL_AUDIT" ;;\n'
                '    *) exit 99 ;;\n'
                'esac\n'
            )
            lake.chmod(0o755)
            result = subprocess.run(
                [str(root / "build.sh")], cwd=root.parent, capture_output=True, text=True,
                env={**os.environ, "PATH": f"{root}:{os.environ['PATH']}",
                     "FAIL_BUILD": str(fail_build), "FAIL_AUDIT": str(fail_audit)},
            )
            commands = (root / "commands").read_text().splitlines()
            logs = {p.name: p.read_text() for p in (root / "evidence").iterdir()}
            return result, commands, logs

    def test_build_then_audit(self):
        result, commands, logs = self.run_build()
        self.assertEqual(result.returncode, 0)
        self.assertEqual(commands, [
            "--no-cache --wfail build",
            "env lean -j 2 -M 4096 -E warning DinovLean/Axioms.lean",
        ])
        self.assertEqual(result.stdout, "build\naudit\n")
        self.assertEqual(result.stderr, "")
        self.assertEqual(logs, {"build.log": "build\n", "axioms.log": "audit\n"})

    def test_build_failure_stops_audit(self):
        result, commands, logs = self.run_build(fail_build=17)
        self.assertEqual(result.returncode, 17)
        self.assertEqual(commands, ["--no-cache --wfail build"])
        self.assertEqual(logs, {"build.log": "build\n"})

    def test_audit_failure_propagates_through_tee(self):
        result, commands, logs = self.run_build(fail_audit=23)
        self.assertEqual(result.returncode, 23)
        self.assertEqual(len(commands), 2)
        self.assertEqual(logs["axioms.log"], "audit\n")


if __name__ == "__main__":
    unittest.main()
