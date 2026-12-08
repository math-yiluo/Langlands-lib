# The exceptional long intertwining integral over \(\mathbb C\)

This module proves the second assertion of `KPComplexExceptionalWhittakerStatement`
(Kazhdan–Patterson, *Metaplectic forms*, Theorem I.6.4(c), complex case). For continuous
characters \(\chi_0,\dots,\chi_m\) of \(\mathbb C^\times\) with `IsKPComplexExceptional m n` and
\(0<n\), and every Haar measure \(\mu\) on the upper unipotent group (Borel structure), the long
intertwining integral `kpComplexLongIntertwiningIntegral μ f` of a vector \(f\) of
`principalSeries ℂ (m + 1) χ` lies in the principal series of the reversed characters
\(i\mapsto\chi_{m-i}\) (`longIntertwining_mem`).

- `trivialPhase r` is the constant phase \(1\), and `longIntertwining_entryHaar_eq_phaseIntegral`
  identifies `kpComplexLongIntertwiningIntegral (entryHaar ν (m + 1))` with
  `phaseIntegral (trivialPhase m) ν` (using \(w^{-1}=\) `weylLong`).
- `longIntertwining_mem_entryHaar`: the statement for `entryHaar ν (m + 1)`. Smoothness is
  `contMDiff_phaseIntegral`, since the principal series is the standard module of
  `exceptionalData m χ hχ` (`principalSeries_eq_exceptionalData`) and its exponents are strictly
  dominant (`isStrictlyDominant_exponent`). Covariance is `longIntegral_diag_mul`.
- `longIntertwining_smul_measure`: scaling the measure by \(c\ge0\) scales the integral by \(c\).
- `longIntertwining_mem`: every Haar measure is \(c\,\)`entryHaar lebesgueHaar (m + 1)`
  (`exists_eq_smul_entryHaar`), and the principal series is a submodule.
