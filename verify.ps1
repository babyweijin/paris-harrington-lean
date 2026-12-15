param([string]$LeanExe = '')
$ErrorActionPreference = 'Stop'
Push-Location -LiteralPath $PSScriptRoot
try {
    if (!$LeanExe) {
        $portable = Join-Path $env:TEMP 'codex-vieta-lean412\lean-4.12.0-windows\bin\lean.exe'
        if (Test-Path -LiteralPath $portable) { $LeanExe = $portable }
        else { $LeanExe = (Get-Command lean -CommandType Application).Source }
    }
    $version = & $LeanExe --version
    if ($LASTEXITCODE -ne 0) { throw 'Lean version check failed' }
    $src = 'ParisHarrington.lean'
    $result = & $LeanExe $src
    if ($LASTEXITCODE -ne 0) { $result; throw 'Lean proof check failed' }
    $names = 'block_iff','infinite_ramsey','compactness','uniform_bound','generalized','paris_harrington'
    foreach ($name in $names) {
        $report = @($result | Where-Object { $_.StartsWith("'ParisHarrington.$name' depends on axioms: ") })
        if ($report.Count -ne 1 -or $report[0] -notmatch "\[propext, (Classical\.choice, )?Quot\.sound\]$") {
            throw "Unexpected or missing axiom report for $name"
        }
    }
    $hash = (Get-FileHash -LiteralPath $src -Algorithm SHA256).Hash
    $log = @($version; "SHA256 $hash  $src"; $result; 'Lean exit code 0. Six axiom reports checked.')
    $log | Set-Content -LiteralPath verification.txt -Encoding utf8
    $log
} finally {
    Pop-Location
}
