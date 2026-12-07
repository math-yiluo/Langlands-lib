# The composition of presentations, reduced to its inputs

## Statement

`unnormalizedPresentationCompositionReductionFor` proves
`UnnormalizedPresentationCompositionReductionFor F` for every `RCLike` field `F`
with its Borel σ-algebra. `unnormalizedPresentationCompositionReduction`
proves `UnnormalizedPresentationCompositionReduction`, the conjunction over
`ℝ` and `ℂ`. Both statements are defined in
`Langlands.Representation.NormalizedIntertwining.Archimedean.PresentationCompositionInputs`.
The statement is the implication

```lean
BlockUniformModerateGrowthFor F →
  CompactPictureParameterIndependenceFor F →
  InducedAdmissibilityFor F →
  IntertwiningMajorantIntegrabilityFor F →
  UnnormalizedPresentationCompositionFor F
```

Its conclusion is the composition property of presentations of unnormalized
intertwining operators for length-additive products, defined in
`Langlands.Representation.NormalizedIntertwining.Archimedean.UnnormalizedExistenceInputs`.
Let `ℓ(σ₁σ₂) = ℓ(σ₁) + ℓ(σ₂)`, let `P₂` be a presentation of `M(σ₂, π, s)`
and `P₁` one of `M(σ₁, σ₂π, σ₂s)`. Then `M(σ₁σ₂, π, s)` has a presentation.
This is the meromorphic form of property (J2) of J. Arthur, *Intertwining
operators and residues I. Weighted characters*, J. Funct. Anal. 84 (1989),
§1, printed p. 26.

## Proof

Fix the data and the presentations `P₂` (threshold `c₂`) and `P₁` (threshold
`c₁`).

**Inversions.** The hypothesis on the cardinalities of the inversion sets
gives
`ℓ(σ₁σ₂) = ℓ(σ₁) + ℓ(σ₂)` through
`permutationInversionCount_eq_card_permutationInversions`. Then
`permutationInversions_mul_of_length_additive`
(`Langlands.Group.GL.PermutationInversionComposition`) writes the inversion
set of `σ₁σ₂` as the union of the inversion set of `σ₂` and the transport
by `σ₂⁻¹` of the inversion set of `σ₁`. Hence a parameter `s` with
`Re(s_i − s_j) > c` on the inversions of `σ₁σ₂`, for
`c = max(c_M, max(c₁, c₂))`, satisfies the condition of `P₂` at `s` and the
condition of `P₁` at `σ₂s`. Here `c_M` is the threshold of
`exists_integrable_intertwiningIntegrand` (`CompositionIntegrability`) for
`σ₁σ₂`. It comes from the growth and majorant hypotheses and serves for all
`K`-finite functions at once.

**The composite family.** Let `R` be the range of the compact picture of
`I(π, 0)`. By parameter independence it is the range of the compact picture of
every `I(π, s)`. Let `p` be a linear projection onto `R`, along a complement
given by `exists_isCompl`. The composite meromorphic family has:

- denominator `t ↦ P₁.den(σ₂t) · P₂.den(t)`, entire because
  `t ↦ σ₂t` is linear;
- numerator `t ↦ P₁.num(σ₂t) ∘ P₂.num(t)` (`coefficientIntertwinersComp`);
- chart numerator `t ↦ P₁.chartNumerator(σ₂t) ∘ P₂.chartNumerator(t) ∘ p`.
  The chart identity for a `K`-finite `f` follows from those of `P₁` and `P₂`
  and `p(cr f) = cr f`. Each chart value `(chartNumerator t φ)(k, m)` is
  entire in `t` by `differentiable_chartNumerator_comp`
  (`CompositionHolomorphy`), applied to `pφ ∈ R`. That lemma needs the
  permuted blocks `σ₂π` to be admissible, which holds because the blocks
  `π_i` are irreducible admissible.

The denominator does not vanish identically. At
`s₀ = (−(|c| + 1) i)_i` every inversion `(i, j)`, with `i < j`, has
`Re(s₀,i − s₀,j) = (|c| + 1)(j − i) > c`. So both factor presentations are
regular there, and their denominators are nonzero.

**The cone.** For `s` beyond the threshold `c`, both denominators are nonzero,
so the composite family is regular at `s`. Its value is
`(P₁.den(σ₂s) P₂.den(s))⁻¹ P₁.num(σ₂s) P₂.num(s) = P₁.value(σ₂s) ∘ P₂.value(s)`.
`P₂.value(s)` is the intertwining integral for `σ₂` at `s`, and
`P₁.value(σ₂s)` is the one for `σ₁` at `σ₂s`. The integral for `σ₁σ₂`
converges absolutely for every `K`-finite function by
`exists_integrable_intertwiningIntegrand`. So `isIntertwiningIntegral_comp`
(`CompositionIntegral`) shows that the composite is the intertwining integral
for `σ₁σ₂` at `s`.

## Supporting modules

- `CompositionGeometry`: Tits lifts and Weyl representatives multiply along
  length-additive products. The inversion coordinates of `σ₁σ₂` are a
  measure-preserving reparametrization of those of the two factors.
- `CompositionIntegral`: the Fubini argument composing intertwining integrals.
- `CompositionEvaluation`: evaluation coordinates on finite-dimensional
  spaces of functions.
- `CompositionGrowth`: one growth exponent for all `K`-finite functions of a
  block induction.
- `CompositionIntegrability`: one convergence threshold for all `K`-finite
  functions.
- `CompositionHolomorphy`: holomorphy of composite chart numerators.
