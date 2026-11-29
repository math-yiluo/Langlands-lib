# Continuous representatives of smoothed weighted functions on `[G]`

Module `Langlands.Global.AdelicTemperedCoefficients` gives continuous representatives to vectors
of the weighted model of `Langlands.Global.AdelicTemperedWeightedAction` that are smoothed by a
bounded measurable compactly supported function on `G(𝔸)`.

Let `σ = rationalLogHeight F G rho` on `[G] = G(F) \ G(𝔸)` and `m ∈ ℕ`. In the weighted model an
element `F ∈ L²([G])` stands for the function `σ^m F` of `L²([G], σ^{-2m})`.

`IsHeightRepresentative rho m F c` says: `c : G(𝔸) → ℂ` is continuous, left `G(F)`-invariant
(`c(q x) = c(x)` for `q ∈ G(F)`), and `F(y) = σ(y)^{-m} c(y.out)` for almost every `y ∈ [G]`. So
`c` is a continuous representative, pulled back to `G(𝔸)`, of the weighted function `σ^m F`.

## Declarations

- `eq_zero_of_out_ae_eq_zero`: a continuous left `G(F)`-invariant function `d` on `G(𝔸)` with
  `d(y.out) = 0` for almost every `y ∈ [G]` vanishes identically.
- `IsHeightRepresentative.unique`: height representatives of the same `F` are equal.
- `IsHeightRepresentative.add`, `.smul`, `.zero`, `.sum`: representatives are additive and
  homogeneous.
- `IsHeightRepresentative.translate`: if `c` represents `F`, then `x ↦ c(x g)` represents
  `π_m(g) F` (for connected reductive `G`).
- `IsHeightRepresentative.exists_ne_zero`: if `F ≠ 0`, then `c(y.out) ≠ 0` for some `y`.
- `IsHeightRepresentative.memLp`: `y ↦ c(y.out) / σ(y)^m` is in `L²([G])`.
- `IsHeightRepresentative.integral_mul_conj`: for `Θ` with `y ↦ Θ(y.out) σ(y)^m` in `L²([G])`,
  `∫_{[G]} c(y.out) conj(Θ(y.out)) dy = ⟨Θ σ^m, F⟩`.
- `integral_rightTranslate_mul_conj`: for `f ∈ L²([G])` and such `Θ`,
  `∫_{[G]} f(y g) conj(Θ(y.out)) dy = ⟨Θ σ^m, σ^{-m} R(g) f⟩`.
- `exists_bound_heightPower_mk`: `σ(G(F) b)^m` is bounded for `b` in a compact set.
- `memLp_indicator_heightPower_mul`: for `F ∈ L²([G])` and compact `K`,
  `b ↦ 1_K(b) σ(G(F) b)^m F(G(F) b)` is in `L²(G(𝔸))`.
- `exists_isHeightRepresentative_integrated`: for bounded measurable compactly supported `φ`
  there is `C` such that every `F ∈ L²([G])` gives a height representative `c` of
  `∫ φ(g) π_m(g) F dg` with `‖c(1)‖ ≤ C ‖F‖`.

## Proofs

`eq_zero_of_out_ae_eq_zero`: if `d(x₀) ≠ 0`, the set `U = {d ≠ 0}` is open and nonempty, its image
`V` in `[G]` is open (the projection is an open quotient map), and `d(y.out) ≠ 0` on `V` by
`G(F)`-invariance, so `V` is null. Its preimage in `G(𝔸)` is `G(F)`-invariant and, through a
measurable fundamental domain (`rationalQuotientHaarMeasure_eq`,
`IsFundamentalDomain.measure_zero_of_invariant`), Haar-null; but it is a nonempty open set, of
positive Haar measure.

Uniqueness applies this to `c - c'`, cancelling the nonzero factor `σ^{-m}`. Additivity and
homogeneity are pointwise. For `translate`, `y.out g = q (y g).out` with `q ∈ G(F)`
(`out_mk_eq_rational_mul`), so `c((y g).out) = c(y.out g)` by invariance, and the factors
`heightRatio` and `σ^{-m}` combine to `σ(y)^{-m}`. The `L²` and inner product statements unfold the
almost-everywhere identity `F = σ^{-m} c(·.out)`.

`exists_isHeightRepresentative_integrated`: put `u(b) = σ(G(F) b)^m F(G(F) b)` on `G(𝔸)` (left
`G(F)`-invariant, and square integrable on compact sets by `memLp_indicator_heightPower_mul`, which
rests on `exists_eLpNorm_compact_pullback_le` of `Langlands.Global.RationalQuotientUnfolding`).
Define `c(x) = ∫ φ(g) u(x g) dg = ∫ φ(x⁻¹ b) u(b) db` (left invariance of Haar measure,
`integral_mul_left_eq_self`).

- `c` is continuous by `continuous_integral_leftTranslate_mul` of
  `Langlands.Analysis.LocalConvolutionContinuity`, and left `G(F)`-invariant because `u` is.
- The identity `∫ φ(g) π_m(g) F dg = σ^{-m} c(·.out)` almost everywhere comes from
  `Langlands.Analysis.weightedTranslationPointwise` (module
  `Langlands.Representation.Unitary.WeightedTranslationPointwise`) with the action
  `(y, g) ↦ y g`, the multiplier `heightRatio`, bounded by `(1 + B)^m` on the support of `φ`
  where `B` bounds `log max(1, ‖g‖)` there, and integrability of `g ↦ φ(g) π_m(g) F` from joint
  continuity of `π_m` (`integrable_smul_orbit_of_test`). Pointwise,
  `heightRatio(g, y) F(y g) = σ(y)^{-m} σ(y g)^m F(y g) = σ(y)^{-m} u(y.out g)`, because
  `y g = G(F)(y.out g)`; integrating against `φ(g)` gives `σ(y)^{-m} c(y.out)`.
- `‖c(1)‖ = ‖∫ φ u‖ ≤ ‖φ‖₂ ‖1_K u‖₂` with `K` the support of `φ` (`norm_integral_mul_le`), and
  `‖1_K u‖₂ ≤ (S² N)^{1/2} ‖F‖₂` by `exists_eLpNorm_compact_pullback_le`, where `S` bounds
  `σ(G(F) b)^m` on `K` (`exists_bound_heightPower_mk`, via `rationalLogHeight_mk_le` and
  continuity of the Library's `adelicLogHeight`).

## Provenance

The continuity of `x ↦ ∫ φ(g) u(x g) dg` for `u ∈ L²_loc` is the standard smoothing of functions
on `Γ \ G` by convolution (for automorphic forms, `R(φ)` maps `L²(G(F) \ G(𝔸))` into continuous
functions). The bound on `c(1)` is the estimate that makes `F ↦ (R(φ) F)(1)` a continuous
functional on the weighted space, as in J. Bernstein, *On the support of Plancherel measure*, 1988,
§3.4 (where such evaluations are controlled by local Sobolev norms). Derived here from the
modules named above.
