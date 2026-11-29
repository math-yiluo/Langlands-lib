# Growth of matrix coefficients along a central scaling

The module `Langlands.Representation.Archimedean.RealLanglandsDominanceAsymptotics` turns the
limit formula of `RealParabolicLimitValue` into two-sided growth estimates for the matrix
coefficients of a real standard module along the central scaling of a standard Levi subgroup.
Everything is in the namespace `Langlands.Archimedean.RealLanglandsDominance`. The results
are derived: they repackage the convergence of the approximating integrals of the limit
pairing (the leading-term asymptotics of matrix coefficients along a parabolic subgroup) as
growth estimates.

## Setting

Fix block sizes `sz : Fin c → ℕ` with `N = ∑ sz i`, the class `cls sz p` of a position
`p < N` (the block containing it), and for `s > 0` the central element
`d_s = scaleGL sz s = diag(s^{cls p})`.

- `scaleChar sz χ hs` is the value `c(s)` at `d_s` of the character of the dual principal series
  of `χ`, `principalSeriesCharacter ℝ N (dualChar χ)` evaluated at the vector `scaleVec sz s`.
- `scaleExponent sz t = ∑_p cls(p) · (−t_p + (N − 1)/2 − p)`.
- `norm_scaleChar`: if `χ` is a signed power with exponents `e` (`IsSignedPower χ e`), then
  `|c(s)| = s ^ scaleExponent sz (Re e)`. This is `norm_principalSeriesCharacter` for the dual
  character, a product of powers of `s`, collected by `Real.rpow_sum_of_pos`.
- `scaleChar_ne_zero`: consequently `c(s) ≠ 0`.
- `torusMeasure_real_pos`: the compact torus of the limit pairing has positive total measure,
  a product of the lengths `2π` of the intervals `(0, 2π]`.

## Results

All three main results assume the two statements on which the limit formula rests,
`RealLeviChartIntegrableStatement` and `RealLeviParabolicIntegrationStatement`, and the
exponent conditions of the limit along the parabolic subgroup: for a list `ds` of real blocks
of rank `N`, the position exponents `t = realPositionBlockExponent ds` are nonincreasing in the
position and strictly decrease from one class to a later one. Let `u` be an `O(N)`-finite
function of the dual principal series of `realPositionCharacter ds`, `h` an `O(N)`-finite
function of `realStandardModule N ds`, and

`M(s) = ∫_{O(N)} u(κ d_s) h(κ) dκ`.

- `tendsto_scaled`: there is `K > 0` with `c(n+1)⁻¹ M(n+1) → K · Θ(u, h)` as `n → ∞`, where
  `Θ = RealLeviPairing.theta (slots ds N)` is the limit pairing.
- `exists_upper`: for some `B`, `|M(n+1)| ≤ B |c(n+1)|` for all large `n`.
- `exists_lower`: if `Θ(u, h) ≠ 0`, then for some `ε > 0`, `ε |c(n+1)| ≤ |M(n+1)|` for all
  large `n`.

## Proofs

`tendsto_scaled`: `RealParabolicLimitValue.exists_integral_torus_scale_eq` gives a constant
`C > 0` such that the approximating integral at scale `s`, an integral over the compact Levi
subgroup, the unipotent coordinates `X` and the torus of `slots ds N`, equals
`c(s)⁻¹ · T · C⁻¹ · M(s)`, with `T` the total measure of the torus; its hypothesis that the
slots stay inside one class is `RealLeviLimit.slots_cls_eq`. Hence `c(s)⁻¹ M(s)` is
`C / T` times the approximating integral, and `RealParabolicLimitValue.tendsto_integral_scale`
says that the approximating integrals at `s = n + 1` converge to the integral defining
`Θ(u, h)`. The constant is `K = C / T`.

`exists_upper` and `exists_lower` take norms in `tendsto_scaled`: eventually
`|c(n+1)|⁻¹ |M(n+1)|` is below `|K Θ(u, h)| + 1`, and, when `Θ(u, h) ≠ 0`, above
`|K Θ(u, h)| / 2 > 0`. Multiplying by `|c(n+1)| > 0` gives the bounds with
`B = |K Θ(u, h)| + 1` and `ε = |K Θ(u, h)| / 2`.
