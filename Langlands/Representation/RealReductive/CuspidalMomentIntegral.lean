import Langlands.Representation.RealReductive.CuspidalCartanMoment
import Langlands.Representation.RealReductive.CompactCartanExponentialProof
import Langlands.Representation.RealReductive.CompactCartanTranslationData
import Langlands.Representation.RealReductive.CartanRegularExponentialProof
import Langlands.Representation.RealReductive.RegularHaar
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # Integration of the compact Weyl sum in an elliptic moment -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

open Langlands.LinearLieGroup MeasureTheory MeasureTheory.Measure Set

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G) [ConnectedSpace G]

/-- The regular elements have full Haar measure in a compact Cartan of a connected group. -/
theorem ae_isRegular_compactCartanSubgroup (𝔱 : LieSubalgebra ℝ R.lieAlgebra)
    (ht : R.IsCompactCartan 𝔱) [MeasurableSpace (R.compactCartanSubgroup 𝔱)]
    [BorelSpace (R.compactCartanSubgroup 𝔱)] (τ : Measure (R.compactCartanSubgroup 𝔱))
    [τ.IsHaarMeasure] : ∀ᵐ t : R.compactCartanSubgroup 𝔱 ∂τ, R.IsRegular (t : G) := by
  let T := R.compactCartanSubgroup 𝔱
  let : CompactSpace T := R.compactSpace_compactCartanSubgroup ht
  let E : 𝔱 → T := fun X => ⟨R.exp (X : R.lieAlgebra), (compactCartanCharacterData R 𝔱 ht).1 X⟩
  have hE : Continuous E := (R.continuous_exp.comp continuous_subtype_val).subtype_mk _
  have hs : Function.Surjective E := by
    intro t
    obtain ⟨X, hX⟩ := compactCartanExponential R 𝔱 ht t
    exact ⟨X, Subtype.ext hX⟩
  let : ConnectedSpace T := hs.connectedSpace hE
  let i := R.toUnits.comp T.subtype
  let H := i.range
  have hi : Continuous i := R.isEmbedding.continuous.comp continuous_subtype_val
  have hcl : IsClosed (H : Set 𝔸ˣ) := (isCompact_range hi).isClosed
  let : MeasurableSpace H := borel H
  let : BorelSpace H := ⟨rfl⟩
  have he : Continuous i.rangeRestrict := hi.subtype_mk _
  let : ConnectedSpace H := i.rangeRestrict_surjective.connectedSpace he
  let : IsHaarMeasure (τ.map i.rangeRestrict) :=
    isHaarMeasure_map_of_isFiniteMeasure τ i.rangeRestrict he i.rangeRestrict_surjective
  let p := R.weylDiscriminantNumerator
  have hp : AnalyticOnNhd ℝ p.val univ :=
    analyticOnNhd_comp_of_mem_polynomialFunctions analyticOnNhd_id p.property
  obtain ⟨X, hX⟩ := R.cartanRegularElements_nonempty ht.1
  obtain ⟨s, hsreg⟩ := ((cartanRegularExponential R).2 𝔱 ht.1 X hX).exists
  have hne (z : H) : ∃ y ∈ connectedComponent z, p.val (y : 𝔸ˣ) ≠ 0 := by
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    refine ⟨i.rangeRestrict (E ⟨s • X, 𝔱.smul_mem s hX.1⟩), mem_univ _, ?_⟩
    exact (R.isRegular_iff_weylDiscriminantNumerator_ne_zero _).mp hsreg
  have hae := (isExpLieAlgebra_of_isClosed H hcl).ae_ne_zero_of_analytic
    (τ.map i.rangeRestrict) hp hne
  filter_upwards [ae_of_ae_map he.measurable.aemeasurable hae] with t ht'
  exact (R.isRegular_iff_weylDiscriminantNumerator_ne_zero _).mpr ht'

/-- Each compact Weyl conjugation preserves the probability Haar measure. -/
theorem measurePreserving_compactWeylConjugation (𝔱 : LieSubalgebra ℝ R.lieAlgebra)
    (ht : R.IsCompactCartan 𝔱) [MeasurableSpace (R.compactCartanSubgroup 𝔱)]
    [BorelSpace (R.compactCartanSubgroup 𝔱)] (τ : Measure (R.compactCartanSubgroup 𝔱))
    [τ.IsHaarMeasure] [IsProbabilityMeasure τ] (w : R.compactWeylGroup 𝔱) :
    MeasurePreserving (R.compactWeylConjugation 𝔱 w) τ τ := by
  let := R.compactSpace_compactCartanSubgroup ht
  let e := R.compactWeylConjugation 𝔱 w
  have he := R.continuous_compactWeylConjugation 𝔱 w
  let : IsHaarMeasure (τ.map e) :=
    isHaarMeasure_map_of_isFiniteMeasure τ e.toMonoidHom he e.surjective
  let : IsProbabilityMeasure (τ.map e) :=
    (Measure.isProbabilityMeasure_map_iff he.measurable.aemeasurable).mpr inferInstance
  exact ⟨he.measurable, isHaarMeasure_eq_of_isProbabilityMeasure _ _⟩

/-- A nonzero integral paired with a nonzero multiple of the Weyl sum gives a
nonzero elliptic moment. Only the identity on the regular subset is needed. -/
theorem cartanMoment_ne_of_weyl_sum (h : R.zeroGroup = ⊤)
    (𝔱 : LieSubalgebra ℝ R.lieAlgebra) (ht : R.IsCompactCartan 𝔱)
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
    [MeasurableSpace (R.compactCartanSubgroup 𝔱)] [BorelSpace (R.compactCartanSubgroup 𝔱)]
    (τ : Measure (R.compactCartanSubgroup 𝔱)) [τ.IsHaarMeasure] [IsProbabilityMeasure τ]
    (f : G → ℂ) (Θ : R.zeroGroup → ℂ) (ψ : R.compactCartanSubgroup 𝔱 → ℂ)
    (hψ : Continuous ψ) (hne : (∫ t, ψ t ∂τ) ≠ 0) (c : ℂ) (hc : c ≠ 0)
    (heq : ∀ t : R.compactCartanSubgroup 𝔱, R.IsRegular (t : G) →
      (|R.weylDiscriminant (t : G)| : ℝ) * Θ ((R.fullSliceEquiv h).symm (t : G)) *
        (∫ x : R.zeroGroup, f ((x : G)⁻¹ * (t : G) * (x : G)) ∂μ) =
        c * ∑ᶠ w : R.compactWeylGroup 𝔱, ψ (R.compactWeylConjugation 𝔱 w⁻¹ t)) :
    R.cartanMoment h 𝔱 μ τ f Θ ≠ 0 := by
  classical
  let := R.compactSpace_compactCartanSubgroup ht
  let := R.finite_compactWeylGroup_of_isCompactCartan ht
  let := Fintype.ofFinite (R.compactWeylGroup 𝔱)
  have hreg : ∀ᵐ t ∂τ, t ∈ {t : R.compactCartanSubgroup 𝔱 | R.IsRegular (t : G)} :=
    R.ae_isRegular_compactCartanSubgroup 𝔱 ht τ
  have hw (w : R.compactWeylGroup 𝔱) :
      (∫ t, ψ (R.compactWeylConjugation 𝔱 w⁻¹ t) ∂τ) = ∫ t, ψ t ∂τ := by
    have hp := R.measurePreserving_compactWeylConjugation 𝔱 ht τ w⁻¹
    exact (integral_map hp.measurable.aemeasurable hψ.aestronglyMeasurable).symm.trans
      (by rw [hp.map_eq])
  have hi (w : R.compactWeylGroup 𝔱) (_ : w ∈ Finset.univ) :
      Integrable (fun t => ψ (R.compactWeylConjugation 𝔱 w⁻¹ t)) τ :=
    (hψ.comp (R.continuous_compactWeylConjugation 𝔱 w⁻¹)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold cartanMoment
  rw [Measure.restrict_eq_self_of_ae_mem hreg,
    integral_congr_ae (hreg.mono heq), integral_const_mul]
  simp_rw [finsum_eq_sum_of_fintype]
  rw [integral_finsetSum _ hi]
  simp_rw [hw]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_ne_zero hc (mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) hne)

end Langlands.RealReductive.RealReductiveGroup
