# A weighted right action on `L²([G])`

Module `Langlands.Global.AdelicTemperedWeightedAction` models the weighted space
`L²([G], σ_{[G]}^{-2m})` and its right translations on the unweighted `L²([G])`, where
`[G] = G(F) \ G(𝔸)` carries `rationalQuotientHaarMeasure F G`, `σ_{[G]} = rationalLogHeight
F G rho` is the logarithmic height (`σ_{[G]} ≥ 1`), and `m ∈ ℕ`.

Multiplication by `σ_{[G]}^{-m}` is an isometry from `L²([G], σ_{[G]}^{-2m})` onto `L²([G])`.
Transported by it, the inclusion `L²([G]) ⊆ L²([G], σ_{[G]}^{-2m})` becomes multiplication by
`σ_{[G]}^{-m}` on `L²([G])`, and right translation `F ↦ F(· g)` becomes
`π_m(g) F = (σ_{[G]}(· g) / σ_{[G]})^m · F(· g)`.

## Declarations

General `L²` multiplication operators (any measure space `(X, ν)`):

- `memLp_mul_of_norm_le`, `l2MultiplicationLinear`, `norm_l2MultiplicationLinear_le`,
  `l2Multiplication`, `coeFn_l2Multiplication`, `norm_l2Multiplication_apply_le`: multiplication
  by a measurable function `h` with `‖h‖ ≤ C` is a bounded operator on `L²(ν)` of norm at most
  `C`, acting almost everywhere by `x ↦ h(x) F(x)`.

Heights on `[G]`:

- `rightTranslate_eq_mk_out`: `y · g = G(F)(y.out g)` in `[G]`.
- `heightPower rho m y = σ_{[G]}(y)^m`, with `one_le_heightPower`, `heightPower_pos`,
  `measurable_heightPower` and `heightPower_rightTranslate_le`:
  `σ_{[G]}(y g)^m ≤ (1 + log max(1, ‖g‖))^m σ_{[G]}(y)^m` (from
  `rationalLogHeight_mk_mul_le` of `Langlands.Global.AdelicLogHeightTranslation` and
  `σ_{[G]} ≥ 1`).
- `heightInverse rho m y = σ_{[G]}(y)^{-m}` (complex valued, norm at most `1`) and
  `heightInverseMultiplication rho m`, multiplication by it on `L²([G])`
  (`coeFn_heightInverseMultiplication`).
- `heightRatio rho m g y = σ_{[G]}(y g)^m / σ_{[G]}(y)^m`, measurable, with
  `norm_heightRatio_le`: `‖heightRatio rho m g y‖ ≤ (1 + log max(1, ‖g‖))^m`; `heightRatio_one`
  and the cocycle identity `heightRatio_mul`.

Joint continuity:

- `continuous_apply_of_locallyBounded_of_dense`: a family of bounded operators `π(g)` on a normed
  space, with operator norms locally bounded in `g` and `g ↦ π(g) d` continuous for `d` in a
  dense set, is jointly continuous in `(g, x)`.

The weighted action (for connected reductive `G`, which makes Haar measure on `G(𝔸)` unimodular):

- `measurePreserving_rightTranslate_of_reductive`: right translation preserves the measure on
  `[G]` (the Library's `measurePreserving_rightTranslate_rationalQuotientHaarMeasure` under
  `adelicHaarUnimodularity`).
- `coeFn_rightAction`: the Library's `rationalQuotientL2RightAction` acts by `F ↦ F(· g)` almost
  everywhere.
- `weightedRightOperator`, `coeFn_weightedRightOperator`, `norm_weightedRightOperator_le`:
  `π_m(g) = M_{heightRatio g} ∘ R(g)`, of norm at most `(1 + log max(1, ‖g‖))^m`.
- `weightedRightAction rho m hG`: `π_m` as a monoid homomorphism
  `G(𝔸) → (L²([G]) →L L²([G]))`, with `weightedRightAction_apply`.
- `heightInverseMultiplication_rightAction`: `σ^{-m} · R(g) F = π_m(g)(σ^{-m} · F)`.
- `heightInverseMultiplication_injective` and `denseRange_heightInverseMultiplication`.
- `continuous_logHeightShift`, `continuous_rightAction_apply` (`g ↦ R(g) F` is continuous) and
  `isContinuousRepresentation_weightedRightAction`: `π_m` is jointly continuous.

## Proofs

The multiplication operator sends `F` to the class of `x ↦ h(x) F(x)`, which is in `L²` by
Mathlib's `MemLp.of_le_mul` (pointwise `‖h F‖ ≤ C ‖F‖`); `Lp.norm_le_mul_norm_of_ae_le_mul` gives
the norm bound and `LinearMap.mkContinuous` the bounded operator.

`weightedRightAction` is a homomorphism: `π_m(1) = 1` by `heightRatio_one`, and
`π_m(g g') = π_m(g) π_m(g')` almost everywhere by the cocycle identity
`heightRatio(g g', y) = heightRatio(g, y) heightRatio(g', y g)` and
`(y g) g' = y (g g')`, using that right translation by `g` is quasi-measure preserving.
The intertwining identity is the pointwise computation
`σ(y)^{-m} F(y g) = (σ(y g)^m / σ(y)^m) · σ(y g)^{-m} F(y g)`.

Injectivity of multiplication by `σ^{-m}` holds because `σ^{-m}` never vanishes. Density of its
range: if `G ∈ L²([G])` is orthogonal to the range, then `0 = ⟨σ^{-m} G, G⟩ = ∫ σ^{-m} ‖G‖²`, a
nonnegative integrand, so `G = 0` almost everywhere.

Joint continuity of `π_m`: the operator norms are bounded by `(2 + log max(1, ‖g₀‖))^m` on the
open set where `log max(1, ‖g‖) < log max(1, ‖g₀‖) + 1` (continuity of the group height, from
the Library's `continuous_adelicSourceNorm`). On the dense range of `σ^{-m}`,
`g ↦ π_m(g)(σ^{-m} F) = σ^{-m} R(g) F` is continuous because the right regular representation is
jointly continuous (the Library's `continuous_rationalQuotientL2RightAction`). The general lemma
`continuous_apply_of_locallyBounded_of_dense` is the usual `ε/4` argument: approximate `x₀` by a
dense vector `d`, and split `π(g) x - π(g₀) x₀ = π(g)(x - d) + (π(g) d - π(g₀) d) + π(g₀)(d - x₀)`.

## Provenance

The weighted spaces `L_w = L²(X, w μ_X)` with the action of the group are those of
J. Bernstein, *On the support of Plancherel measure*, 1988 (literature
`bernstein-1988-support-plancherel`), §3.1, for weights `w` whose translates by a ball `B` are
bounded by `C(B, w) w`; here `X = [G]` with right translations and `w = σ_{[G]}^{-2m}`, for which
`heightPower_rightTranslate_le` gives the bound. The realization on `L²([G])` by multiplication
with `σ_{[G]}^{-m}` lets the construction use the same `L²` type and right regular representation.
