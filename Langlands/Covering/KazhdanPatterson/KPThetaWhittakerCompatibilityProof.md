# The compatibility of the coefficient functions from separation and the one-place step

In `Langlands.Covering.KazhdanPatterson.KPThetaWhittakerCompatibilityProof`,
`kpThetaWhittakerCompatibility` proves `KPThetaWhittakerCompatibilityStatement` from
`Langlands.Covering.KazhdanPatterson.KPThetaWhittakerFiniteExpansion`. For the number field
cover and data of that statement, there is a finite set `S₀` such that whenever
`S₀ ⊆ S ⊆ S'`, any two coefficient functions at `S` and `S'` satisfy

$$c_S(\eta) T(S) = c_{S'}(\eta) T(S') \qquad (\eta \in \widetilde H_{\mathbb A}(S)).$$

This is the compatibility in Kazhdan and Patterson, *Metaplectic forms*, pp. 119–120,
with the factor `T(S)` of their *Corrections*, p. 419. The proof uses two properties.

- the separation of the cosets by the Jacquet integrals over `G̃_𝔸(S)`,
  `KPPlaceSetWhittakerSeparationProperties`
  (`Langlands.Covering.KazhdanPatterson.KPPlaceSetWhittakerSeparationStatement`, Lemma I.3.1 at the places
  of `S`).
- the one-place step, `KPThetaWhittakerPlaceStepProperties`
  (`Langlands.Covering.KazhdanPatterson.KPThetaWhittakerPlaceStepStatement`, the relation between
  `c_S` and `c_{S ∪ {v}}` of the Corrections).

Following `KPThetaWhittakerFiniteExpansion`, write
`H̃_𝔸(S) = kpAdelicTorusPreimage D ⊓ kpPlaceSetCover D S` and `T(S) = kpWhittakerCorrection r S`.

## Results

- `kpThetaWhittakerCoefficientAt_eqOn_of_separation` gives uniqueness under the separation
  hypotheses. For the given Eisenstein character `ω`, family `H` with `IsKPLocalMaximalAbelianFamily`,
  character `ω'` with `IsKPStarCharacter` and nontrivial continuous additive character `ψ` trivial
  on `K`, there is a finite set `S₀` such that
  for `S ⊇ S₀` any two coefficient functions at `S` agree on `H̃_𝔸(S)`.
- `isKPThetaWhittakerCoefficientAt_indicator_of_placeStep` iterates the one-place
  step above `S₀`. For every finite set `T` of places disjoint from a finite
  `S ⊇ S₀` and every coefficient function `c'` at `S ∪ T`, the function equal to `T(T) c'` on
  `H̃_𝔸(S)` and to `0` off it is a coefficient function at `S`.
- `kpThetaWhittakerCompatibilityProperties_of_separation_of_placeStep` deduces
  `KPThetaWhittakerCompatibilityProperties` from `KPPlaceSetWhittakerSeparationProperties`
  and `KPThetaWhittakerPlaceStepProperties` for the same data.
- `kpThetaWhittakerCompatibilityStatement_of_separation_of_placeStep` specializes the deduction
  to the number field cover.

Two private lemmas record that `G̃_𝔸(S) = kpPlaceSetCover D S` and `H̃_𝔸(S)` grow with `S`.

## Proofs

**Uniqueness.** Let `c₁`, `c₂` be coefficient functions at `S ⊇ S₀` and `η ∈ H̃_𝔸(S)`. Let `q`
run over the right cosets of `H̃_{*,𝔸}(S)` in `H̃_𝔸(S)` (the quotient by
`QuotientGroup.rightRel`), let `η_q = Quotient.out q` and let `q₀` be the class of `η`. The
separation at `η_{q₀}` gives `f₀` and `f` satisfying the hypotheses of the expansions of both (the
pure tensor condition `IsKPSphericalPureTensorOutside` unfolds to the two hypotheses on `f` in
`IsKPThetaWhittakerCoefficientAt`), so
`∑ᶠ_q c₁(η_q) Λ_S(η_q, f) = ∑ᶠ_q c₂(η_q) Λ_S(η_q, f)`. For `q ≠ q₀`, `η_q` is not of the form
`h η_{q₀}` with `h ∈ H̃_{*,𝔸}(S)` (otherwise `η_{q₀} η_q⁻¹ = h⁻¹` and `q = q₀`), so the separation
with `ν = 0`, where the flat family is `f` itself (`flatBorelFamily_zero`), gives
`Λ_S(η_q, f) = 0`. So both sums reduce to their term at `q₀` (`finsum_eq_single`), and cancelling
`Λ_S(η_{q₀}, f) ≠ 0` gives `c₁(η_{q₀}) = c₂(η_{q₀})`. Now `η_{q₀} = h η` with
`h = η_{q₀} η⁻¹ ∈ H̃_{*,𝔸}(S)`, and the transformation law
`cᵢ(h η) = (ω'(h) δ_B^{1/2}(h))⁻¹ cᵢ(η)`, whose factor is a nonzero complex number (both
characters take values in `ℂˣ`), gives `c₁(η) = c₂(η)`.

**Iteration.** Induction on `T` (`Finset.induction_on`). For `T = ∅` the function is `c'` itself,
which vanishes off `H̃_𝔸(S)` and has `T(∅) = 1`. For `T = T₀ ∪ {v}` with `v ∉ T₀`, `S ∪ T` is
`(S ∪ T₀) ∪ {v}` and `v ∉ S ∪ T₀`. The one-place step at `S ∪ T₀ ⊇ S₀` makes the restriction of
`T_v c'` to `H̃_𝔸(S ∪ T₀)` a coefficient function at `S ∪ T₀`, and the induction hypothesis makes
the restriction of `T(T₀)` times it to `H̃_𝔸(S)` a coefficient function at `S`. On
`H̃_𝔸(S) ⊆ H̃_𝔸(S ∪ T₀)` this is `T(T₀) T_v c' = T(T) c'` (`Finset.prod_insert`), and both
functions vanish off `H̃_𝔸(S)`.

**Compatibility.** Take `S₀` to be the union of the finite sets for uniqueness and the one-place step.
Given `S₀ ⊆ S ⊆ S'`, put `T = S' \ S`. Then `T` is disjoint from `S` and `S ∪ T = S'`.
Iteration makes the restriction of `T(S' \ S) c_{S'}` to `H̃_𝔸(S)`, extended by zero,
a coefficient function at `S`. For `η ∈ H̃_𝔸(S)`, uniqueness gives
`c_S(η) = T(S' \ S) c_{S'}(η)`. Since `T(S') = T(S) T(S' \ S)` (`Finset.prod_union`),
`c_S(η) T(S) = c_{S'}(η) T(S')`.

For the number field cover, `kpThetaWhittakerCompatibilityStatement_of_placeStep` supplies
`kpPlaceSetWhittakerSeparation` from `KPPlaceSetSeparationProof`. The final theorem applies
this implication to `kpThetaWhittakerPlaceStep` from `KPThetaWhittakerPlaceStepProof`.

No nonvanishing of `T(S)` and no existence of coefficient functions at the intermediate sets is
used.
