import subprocess

def execute(output_path: str) -> str:
    output_file = output_path
    prolog_command = ["swipl", "planner.pl", ">", output_file]

    try:
        with open(output_file, "w", encoding="utf-8") as f_out:
            result = subprocess.run(
                prolog_command,
                stdout=f_out,
                stderr=subprocess.PIPE,
                text=True
            )

        if result.returncode == 0:
            print(f"[✓] Logical engine output saved in '{output_file}'")
        else:
            print(f"[✗] Error during swipl execution:")
            print(result.stderr)

    except FileNotFoundError:
        print("[✗] SWI-Prolog (swipl) not installed.")
    except Exception as e:
        print(f"[✗] Unexpected error: {e}")
    
    return output_file