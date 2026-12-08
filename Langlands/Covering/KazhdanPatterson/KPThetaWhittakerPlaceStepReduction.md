# The one-place step from the fibre identity

The module `Langlands.Covering.KazhdanPatterson.KPThetaWhittakerPlaceStepReduction` proves that
the fibre identity `KPThetaWhittakerPlaceFibreStatement` (module
`KPThetaWhittakerPlaceFibreStatement`) implies the one-place step
`KPThetaWhittakerPlaceStepStatement` of the coefficient functions of Kazhdan and Patterson
(*Metaplectic forms*, Publ. Math. IHÉS 59 (1984), §II.2, p. 119, with the factor `T_v` of
*Corrections to: Metaplectic forms*, Publ. Math. IHÉS 62 (1985), p. 419). It proves neither
statement. The notation is that of `KPThetaWhittakerPlaceFibreStatement.md`.

## Results

- `kpPlaceSetWhittakerIntegral_mul_left`: if `f` satisfies the left transformation law
  `IsBorelInducedLaw p U M hM χ f`, then for `m ∈ M` the Jacquet integral satisfies
  `kpPlaceSetWhittakerIntegral U μ ψ G f (m η) = χ(m) δ_B^{1/2}(m) · kpPlaceSetWhittakerIntegral U μ ψ G f η`,
  with `δ_B^{1/2} = borelHalfModulus p`. Proof: the transformation law applies to the integrand
  `f(m η Y)` at every point, and the constant comes out of the integral (`integral_const_mul`).
- `kpThetaWhittakerPlaceStepProperties_of_fibre`: for every cover `D` and data as in
  `KPThetaWhittakerPlaceStepProperties`,
  `KPThetaWhittakerPlaceFibreProperties … → KPThetaWhittakerPlaceStepProperties …`.
- `kpThetaWhittakerPlaceStepStatement_of_fibre`:
  `KPThetaWhittakerPlaceFibreStatement.{u} → KPThetaWhittakerPlaceStepStatement.{u}`, by applying
  the previous result to the number field cover of `KPThetaWhittakerStatement`.

## Proof of `kpThetaWhittakerPlaceStepProperties_of_fibre`

Let `S₀` be the set given by the fibre identity, and let `S₂` be the finite set of places `w`
where the lifted level does not meet `H̃_w` inside `H w` (finite by the last clause of
`IsKPLocalMaximalAbelianFamily`). Take `S₀ ∪ S₂` as the set of the one-place step. For
`S ⊇ S₀ ∪ S₂`, `v ∉ S` and a coefficient function `c'` at `S ∪ {v}`, put
`c = Set.indicator H̃_𝔸(S) (η ↦ T_v c'(η))`. The three clauses of
`IsKPThetaWhittakerCoefficientAt … S c` are checked as follows.

1. `c` vanishes off `H̃_𝔸(S)` by `Set.indicator_of_notMem`.
2. For `h ∈ H̃_{*,𝔸}(S)` and `η ∈ H̃_𝔸(S)`, the element `h η` lies in `H̃_𝔸(S)`, and the
   transformation law of `c'` applies because `G̃_𝔸(S) ⊆ G̃_𝔸(S ∪ {v})`
   (`kpPlaceSetCover_mono`).
3. Let `f₀`, `f` be as in the expansion clause at `S`, with `f` a pure tensor spherical outside
   `S`. Then `f` is also a pure tensor spherical outside `S ∪ {v}`: its local factors are `1` on
   the lifted level outside `S`, and `D.liftedLevelAway (S ∪ {v}) ⊆ D.liftedLevelAway S` (by
   `D.mem_liftedLevelAway_iff`). The expansion clause of `c'` at `S ∪ {v}` writes the Whittaker
   coefficient of `θ(f₀)` as `∑ᶠ_{y} c'(y) Λ_{S ∪ {v}}(y, f)` over the representatives of
   `KPPlaceSetTorusCosets D H (S ∪ {v})`. The summand `F(y) = c'(y) Λ_{S ∪ {v}}(y, f)` satisfies
   `F(h y) = F(y)` for `y ∈ H̃_𝔸(S ∪ {v})` and `h ∈ H̃_{*,𝔸}` with `h y ∈ H̃_𝔸(S ∪ {v})`: then
   `h ∈ G̃_𝔸(S ∪ {v})`, the transformation law of `c'` gives the factor
   `(ω'(h) δ_B^{1/2}(h))⁻¹`, and `kpPlaceSetWhittakerIntegral_mul_left` with the law of `f ∈ 𝓕_*(ω')`
   gives the factor `ω'(h) δ_B^{1/2}(h)`. Since `S ⊇ S₂`, `finsum_kpPlaceSetTorusCosets_insert`
   (module `KPPlaceSetTorusCosets`) rewrites the sum as
   `∑ᶠ_{q ∈ KPPlaceSetTorusCosets D H S} ∑ᶠ_{x ∈ H v \ H̃_v} F(q.out ι_v(x.out))`, and the fibre
   identity at `η = q.out ∈ H̃_𝔸(S)` turns the inner sum into `T_v c'(q.out) Λ_S(q.out, f)`, which
   is `c(q.out) Λ_S(q.out, f)`.

The first and second clauses use no property of `S`; only the third uses `S ⊇ S₀ ∪ S₂`.
