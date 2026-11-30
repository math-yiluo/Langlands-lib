# Inverse classes and cutoff intervals in local Jacquet–Langlands matching

The module `Langlands.JacquetLanglands.DivisionCoefficientMatchingParameters` proves two facts
about corresponding elements `g ∈ GL_n(F)` and `x ∈ Dˣ` (`Corresponds F D g x`, module
`Langlands.JacquetLanglands.RegularElliptic`: `g` is regular elliptic, `x` is regular and the
characteristic polynomial of `g` is the reduced characteristic polynomial of `x`), for a
finite-dimensional central division algebra `D` over `F`.

## Inverses

`Corresponds.inv` (for `F` of characteristic zero): if `g` and `x` correspond, so do `g⁻¹` and
`x⁻¹`.

Over the splitting field `L` of `finiteGaloisSplittingChart F D`, both elements become
invertible matrices of size `n` with the same characteristic polynomial
(`reducedCharpoly_map_chart`). Hence they have the same determinant and the same reversed
characteristic polynomial (`Matrix.reverse_charpoly`, Mathlib). The characteristic polynomial of
an inverse matrix is determined by the determinant and the reversed characteristic polynomial
(`Matrix.charpoly_inv`, Mathlib), so `g⁻¹` and `x⁻¹` have equal characteristic polynomials over
`L`, and over `F` by injectivity of scalar extension of polynomials. `g⁻¹` is regular semisimple
(`BaseChange.isRegularSemisimple_inv`), its characteristic polynomial is that of `x⁻¹`, and the
criterion `corresponds_iff` gives the correspondence.

## Cutoff windows

`Corresponds.mem_coefficientWindow_iff` (for `F` a nonarchimedean local field): if `g` and `x`
correspond, then `0 ≤ DivisionCutoff.ord F D x < dim_F D` exactly when `0 ≤ ord(det g) < n`.
These are the windows of the reduced-norm cutoff (`DivisionCutoff.cutoff`, module
`Langlands.JacquetLanglands.DivisionCutoffCoefficient`) and of the determinant cutoff
(`BaseChange.SupercuspidalCutoff.cutoff`, module
`Langlands.BaseChange.SupercuspidalCutoffCoefficient`).

By `DivisionCutoff.ord_eq_degree_mul_detOrd`, `DivisionCutoff.ord F D x = n · ord(det g)`, and
`dim_F D = n²` (`reducedNorm_degree_spec`). Since `n > 0`, multiplication by `n` preserves both
inequalities.
