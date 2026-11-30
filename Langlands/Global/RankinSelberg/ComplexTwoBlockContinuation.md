# Continuation of the chamber identity to arbitrary block exponents

Module `Langlands.Global.RankinSelberg.ComplexTwoBlockContinuation`, namespace
`Langlands.Global.RankinSelbergGlobal.ComplexTwoBlockContinuation`. It states no `Prop`-valued
statement.

Two different heights occur. `H(g)^s = heightPower ℂ r t s g` is Shahidi's parabolic height
power, and `ht(g) = complexMatrixHeight g = ∑ |g_ij|² + |(g⁻¹)_ij|²` is Jacquet's matrix height.

- `twistExponent_mem_chamber`: `twistExponent q₁ q₂ s` lies in the strict chamber of `GL_N` when
  `q₁`, `q₂` lie in the chambers of the blocks and `Re (q₂)₀ - Re (q₁)_r < Re s`.
- `integrand μ a hφ q₁ q₂ s X = f_q(w u'(X)) H(w u'(X))^s ψ_(-a)(X_(t,0))` with
  `f_q = inducedSection μ a hφ q₁ q₂`; `norm_heightPower`: `|H(g)^s| = δ_P(m(g))^(Re s/N)`.
  `norm_integrand_le`: suppose `C ≥ 0`, `M : ℕ` and
  `‖f_q(g)‖ ≤ C δ_P(m(g))^(1/2) max(1, ht(g))^M` for all `g`. This is the form of the bound given
  by `exists_inducedSection_bound`. If also `0 ≤ Re s`, then
  `|integrand(X)| ≤ C (4N³)^M ρ(X)^(M - N/2 - Re s)`. The proof combines
  `max(1, ht(w u'(X))) ≤ 4N³ ρ(X)` (`max_height_openCell_le`) with
  `δ_P(m(w u'(X))) ≤ ρ(X)^(-N)` (`leviModulus_openCell_le`). It raises the second inequality to the
  power `1/2 + Re s/N`, the exponent of `δ_P` in `δ_P^(1/2) |H^s|`. The hypothesis `0 ≤ Re s` makes
  this exponent nonnegative, so the inequality keeps its direction. `continuous_integrand`.
- `lineFirst q₁ z = q₁ - z (0, 1, …, r)`, `lineSecond q₂ z = q₂ - z (r+1, …, r+t+1)`: the complex
  line `q + z v` with `v_p = -p`. For real `z > 2 reBound q₁ q₂` both lie in their chambers
  (`lineFirst_mem_chamber`, `lineSecond_mem_chamber`), and the cross condition holds for `z ≥ 0` and
  `Re s > 2 reBound` (`cross_lt`). `differentiable_twistExponent`.
- `continuation` (**main result**): for every `q₁`, `q₂` there is `σ` such that for `Re s > σ` the
  integrand is integrable for `columnMeasure μ r t` and
  `W_N[φ](twistExponent q₁ q₂ s)(1) = ∫ integrand μ a hφ q₁ q₂ s`.
  Proof: fix the disc `S` of radius `R = 2 reBound + 3` about `0`. On the compact images of its
  closure under the lines, `exists_inducedSection_bound` gives `C ≥ 0`, `M` with
  `‖f_q(g)‖ ≤ C δ_P(m(g))^(1/2) max(1, ht(g))^M`; take
  `σ = max(2 reBound, M + (r+1)(t+1) + 1)`. For `Re s > σ` we have `Re s ≥ 0`, since
  `reBound ≥ 0`, so `norm_integrand_le` applies. Then `B(X) = C (4N³)^M ρ(X)^(M - N/2 - Re s)` is
  integrable (`integrable_rho_rpow`, as `N/2 + Re s - M > (r+1)(t+1)`) and dominates the integrands
  along the disc, which are holomorphic in `z`
  (`differentiable_leviFunctional`), so `z ↦ ∫ integrand(q + z v)` is holomorphic on `S`
  (`Langlands.Analysis.dominatedHolomorphicIntegral`). So is `z ↦ W_N[φ](twistExponent(q + z v, s))(1)`.
  They agree for real `z` in `(2 reBound + 1, 2 reBound + 2)` by `chamber_identity`, hence on `S` by
  the identity theorem (`AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq`), in particular at
  `z = 0`.

This is the analytic continuation step: the induced Whittaker functional, as a function of the
inducing parameter, is the entire principal-series Whittaker functional (Shahidi, *On certain
L-functions*, Amer. J. Math. 103 (1981), Proposition 3.2, p. 333, and proof of Theorem 5.1,
p. 352). The continuation in the internal exponents along a complex line is internal.
