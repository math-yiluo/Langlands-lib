# Similitude cohomology from the cohomology of the unitary pair

Module `Langlands.Shimura.PEL.HarrisTaylorCMUnitaryPairCohomology`.

## Setting

`I` is a type with decidable equality, `d : I` and `n : ℕ`. In the Harris matrix model
(`Langlands.Shimura.Unitary.HarrisArchimedeanPair`) the real similitude group is
`HarrisRealGroup n I d`, the similitudes of the involution
`σ = harrisArchimedeanInvolution n I d` on `∏_I M_n(ℂ)`; its pair `harrisPair n I d` has the
centralizer `K_∞ = harrisKInfinity n I d` of the Harris complex structure (which contains the
real scalar similitudes `harrisSplitCentralScalar n I d r = (r · 1, r²)`) and the complex Lie
algebra `HarrisLieAlgebra n I = ℂ × (∏_I 𝔤𝔩_n(ℂ))`, whose first coordinate is the derivative of
the multiplier. The unitary group `σ.unitary` is the kernel
of the multiplier. The Library has two pairs for it:

* `harrisUnitaryStabilizerPair n I d` (`Langlands.Shimura.Unitary.HarrisUnitaryPair`), with group
  `K_c = harrisUnitaryCompact n I d`, the subgroup of `K_∞` of norm-one elements;
* `harrisUnitaryPair n I d` (`Langlands.Shimura.Unitary.HarrisUnitaryArchimedeanPair`), with group
  `K₀,∞ = harrisUnitaryK n I d ⊆ σ.unitary`, the elements whose component at `d` commutes with
  the signature matrix `J_d`, equivalently with the complex structure operator `-i J_d` (the
  component at `d` of `h(i)`).

Both have the Lie algebra `HarrisUnitaryLieAlgebra n I = ∏_I 𝔤𝔩_n(ℂ)`, and
`harrisUnitaryCompactComparison n I d : K_c ≃ₜ* K₀,∞`
(`Langlands.Shimura.Unitary.HarrisUnitaryCompactComparison`) is the identity on matrices.
`harrisUnitaryLieInclusion n I : ∏_I 𝔤𝔩_n(ℂ) → HarrisLieAlgebra n I` is `X ↦ (0, X)`: it sets the
multiplier coordinate to `0`.

For a central simple unitary datum `D : CentralSimpleUnitaryData E F A n` over a CM field `F`
with Harris signature charts `C` for the CM type `harrisCMSection E (algebraMap L F) τ₀`
(`L ⊆ F` imaginary quadratic), the chart of `C` identifies the archimedean centralizer
`D.archimedeanCentralizer C` with `harrisKInfinity n (E →+* ℝ) C.distinguished`
(`D.archimedeanCentralizerChartEquiv C`) and the complex Lie algebra `D.complexLieAlgebra` with
`HarrisLieAlgebra n (E →+* ℝ)` (`D.complexLieChartEquiv C`).

## Contents

### Matrix model

* `harrisUnitaryKInclusion n I d : K₀,∞ →* K_∞` is `k ↦ (k, 1)`, the composite of the inverse of
  `harrisUnitaryCompactComparison` and `harrisUnitaryCompactInclusion : K_c → K_∞`;
  `harrisUnitaryKInclusion_coe` says that its underlying similitude is
  `σ.unitaryInclusion k`.
* `harrisStabilizerToUnitaryPair n I d` and `harrisUnitaryToStabilizerPair n I d` are the maps
  of pairs (`HarishChandraPair.RelativePairHom`) between `harrisUnitaryStabilizerPair` and
  `harrisUnitaryPair` given by the comparison `K_c ≃ K₀,∞` and the identity of `∏_I 𝔤𝔩_n(ℂ)`.
  The adjoint actions agree by the Library theorem `harrisUnitaryStabilizer_adjoint_eq`.
* `harrisUnitaryTensorCohomologyEquiv hn ρ π τ σ hρ hπ q` (for `0 < n`): let `(ρ, π)` be actions
  of `K_∞` and `HarrisLieAlgebra n I` on `V`, and `τ`, `σ` a representation of
  `HarrisRealGroup n I d` and an action of `HarrisLieAlgebra n I` on `W`. If every positive real
  scalar `harrisSplitCentralScalar n I d r` (`0 < r`) acts by `1` on `V ⊗ W` (`hρ`) and the
  generator `harrisSplitCentralLieGenerator n I` of the scalars acts by `0` on `V ⊗ W` (`hπ`),
  then there is a complex linear isomorphism

  `harrisTensorCohomology ρ π τ σ q ≃ harrisUnitaryTensorCohomology ρ' π' τ' σ' q`,

  where `ρ' = ρ ∘ harrisUnitaryKInclusion`, `π' = π ∘ harrisUnitaryLieInclusion`,
  `τ' = τ ∘ σ.unitaryInclusion` and `σ' = σ ∘ harrisUnitaryLieInclusion`; that is,
  `H^q(harrisPair; V ⊗ W) ≅ H^q(harrisUnitaryPair; V ⊗ W)` for the restricted actions.
* `IsHarrisUnitaryTangent.isHarrisTangent_unitaryInclusion`: a curve `γ` in `σ.unitary`
  tangent to `X` (`IsHarrisUnitaryTangent`) gives the curve `σ.unitaryInclusion ∘ γ` in the
  similitude group tangent to `harrisUnitaryLieInclusion n I X` (`IsHarrisTangent`).
* `IsHarrisUnitaryDifferential.eq_comp_harrisUnitaryLieInclusion` (for finite `I` and `0 < n`):
  if `σ` is a differential of `τ` (`IsHarrisDifferential τ σ`) and `ξ` a unitary differential of
  `τ ∘ σ.unitaryInclusion` (`IsHarrisUnitaryDifferential`), then
  `ξ = σ ∘ harrisUnitaryLieInclusion n I`.

### Transport of nonvanishing

`nontrivial_tensorCohomology_of_linearEquiv P ξK ξ e heK heL q h`: for a pair `P` with group `K`
and Lie algebra `L`, actions `(ρ₀, π₀)` on `V₀` and `(ρ, π)` on `V`, and a complex linear
isomorphism `e : V₀ ≃ V` intertwining them (`heK`, `heL`), if
`P.tensorCohomology ρ₀ π₀ ξK ξ q` is nontrivial then so is `P.tensorCohomology ρ π ξK ξ q`, for
any coefficient actions `(ξK, ξ)` on `W`.

### The datum `D`

Namespace `Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel`.

* `unitaryKToCentralizer D C : K₀,∞ →* D.archimedeanCentralizer C` is
  `harrisUnitaryKInclusion` followed by the inverse chart `D.archimedeanCentralizerChartEquiv C`.
* `unitaryLieToComplex D C : ∏_{E →+* ℝ} 𝔤𝔩_n(ℂ) →ₗ⁅ℂ⁆ D.complexLieAlgebra` is
  `harrisUnitaryLieInclusion` followed by the inverse chart `D.complexLieChartEquiv C`.
* `nontrivial_tensorCohomology_of_unitaryRestriction D C ρ hn hξH ρinf πinf hscalar hgen ρ₀ π₀ e
  heK heL hξ q h` (with `Module.Finite ℚ A`, a number field `K` with `Algebra K ℂ`, and an
  algebraic representation `ρ` of `GG ×_ℚ K` on `W`). Write `ξ_ℝ = cmHarrisRealCoefficientRep D C ρ`
  for the representation of `HarrisRealGroup n (E →+* ℝ) C.distinguished` on `ℂ ⊗_K W` given by
  `ρ` in the chart. The hypotheses are:
  * `hξH : IsHarrisDifferential ξ_ℝ ξH`;
  * `(ρinf, πinf)` are actions of `D.archimedeanCentralizer C` and `D.complexLieAlgebra` on `V`;
  * `hscalar`: every positive real scalar of `K_∞` acts by `1` on `V ⊗ (ℂ ⊗_K W)` through
    `ρinf` (in the chart) and `ξ_ℝ`; `hgen`: the scalar generator acts by `0` through `πinf`
    and `ξH`;
  * `(ρ₀, π₀)` are actions of `K₀,∞` and `∏ 𝔤𝔩_n(ℂ)` on `V₀`, and `e : V₀ ≃ₗ[ℂ] V` satisfies
    `e (ρ₀ k v) = ρinf (unitaryKToCentralizer D C k) (e v)` and
    `e (π₀ X v) = πinf (unitaryLieToComplex D C X) (e v)`;
  * `hξ : IsHarrisUnitaryDifferential (ξ_ℝ ∘ σ.unitaryInclusion) ξ`;
  * `h`: `harrisUnitaryTensorCohomology ρ₀ π₀ (ξ_ℝ ∘ σ.unitaryInclusion) ξ q` is nontrivial.

  The conclusion: `(D.archimedeanPair C).tensorCohomology ρinf πinf
  (D.coefficientKRepresentation C ρ) (D.coefficientLie ρ) q` is nontrivial, i.e.
  `H^q(𝔤, K_∞; V ⊗ (ℂ ⊗_K W)) ≠ 0` with the coefficient system of `ρ`.

## Mathematical content

Every element of `K_∞` is the product of an element of `K_c` and a positive real scalar
(Library theorem `harrisKInfinity_compact_mul_scalar`), and every element of
`HarrisLieAlgebra n I` is the sum of an element of `∏_I 𝔤𝔩_n(ℂ)` and a multiple of the scalar
generator (`harrisLie_sub_unitaryProjection`). Hence the relative Lie algebra cohomology of a
module on which the positive scalars act by `1` and their generator by `0` can be computed with
the pair of the unitary group, with `K_∞` replaced by its norm-one part. This is the comparison used when automorphic representations of
a unitary group and of the corresponding similitude group are compared through their
cohomology, as in Clozel (*Représentations galoisiennes associées aux représentations
automorphes autoduales de `GL(n)`*, Publ. Math. IHÉS 73 (1991), §5.2). The module is a derived
formalization in the Harris matrix model; it is not a transcription of a proof in that paper.

## Proofs

* `harrisUnitaryTensorCohomologyEquiv` composes the Library isomorphism
  `harrisUnitaryRelativeCohomologyEquiv` (`Langlands.Shimura.Unitary.HarrisUnitaryRelativeCohomology`),
  from `harrisPair` cohomology to `harrisUnitaryStabilizerPair` cohomology under the hypotheses
  `hρ`, `hπ`, with the isomorphism `cohomologyEquivOfSplitProjection`
  (`Langlands.Representation.Archimedean.RelativeCohomologyRestriction`) for the maps
  `harrisStabilizerToUnitaryPair` and `harrisUnitaryToStabilizerPair`, which are mutually inverse
  on the groups and the identity on the Lie algebra. The compatibility of the coefficient
  actions reduces to `MulEquiv.symm_apply_apply` and definitional equalities.
* `IsHarrisUnitaryDifferential.eq_comp_harrisUnitaryLieInclusion`: both sides are complex
  linear, so by the Library induction principle `harrisUnitaryRealForm_induction` (the real form
  `harrisUnitaryRealForm n I d` spans `∏_I 𝔤𝔩_n(ℂ)` over `ℂ` for `0 < n`) it suffices to compare
  them on a real-form element `X`. The exponential curve `isHarrisUnitaryTangent_expCurve X` is
  tangent to `X` in `σ.unitary`, and its image in the similitude group is tangent to
  `harrisUnitaryLieInclusion n I X`. For every `w` and every linear functional `ℓ`, `ℓ (ξ X w)`
  and `ℓ (σ (harrisUnitaryLieInclusion n I X) w)` are then derivatives at `0` of the same function,
  hence equal (`HasDerivAt.unique`), and `Module.forall_dual_apply_eq_zero_iff` gives
  `ξ X w = σ (harrisUnitaryLieInclusion n I X) w`.
* `nontrivial_tensorCohomology_of_linearEquiv`: `e ⊗ id` and `e⁻¹ ⊗ id` are coefficient
  intertwiners (`coefficientIntertwiners`, checked on pure tensors by `TensorProduct.inductionOn`),
  and the second is a left inverse of the first; the induced map on cohomology is injective
  (`cohomologyMap_injective_of_retraction`), so it carries two distinct classes to two distinct
  classes.
* `nontrivial_tensorCohomology_of_unitaryRestriction`: by
  `IsHarrisUnitaryDifferential.eq_comp_harrisUnitaryLieInclusion`, `ξ` is the restriction of
  `ξH`. The transport lemma moves the nonzero class from `V₀` to `V` with the restricted actions,
  `harrisUnitaryTensorCohomologyEquiv` (applied to the actions of `D` read in the chart) moves it
  to `harrisPair` cohomology, and `tensorCohomologyChartEquiv`
  (`Langlands.Shimura.PEL.HarrisTaylorCMActualDegreeConcentrationProof`) identifies that with the
  cohomology of `D.archimedeanPair C` with coefficients `D.coefficientKRepresentation C ρ` and
  `D.coefficientLie ρ`.
