import Langlands.Endoscopy.GenericIntertwining.ArchimedeanLevelWeight
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanQuotientJacobian

/-! # Transport of the Weyl quotient measure under induction in stages -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift

open Langlands.RealReductive _root_.MeasureTheory QuotientIntegration
open scoped Pointwise

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P : ParabolicPair R} {Q S : ParabolicPair P.zeroLevi} (w : WeylLift Q S)

theorem continuous_quotientEquiv : Continuous w.quotientEquiv := by
  apply (leftQuotient_isOpenQuotientMap w.intersection).isQuotientMap.continuous_iff.mpr
  exact (leftQuotient_isOpenQuotientMap w.ambient.intersection).continuous.comp
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk
      (fun n : radical S => P.coe_mem_refinement_coverN_id S n))

private theorem radical_factors (n : radical (P.refinement S)) :
    ∃ y : radical S, ∃ t : G, t ∈ P.nilradicalSubgroup ∧
      ((y : P.zeroLeviSubgroup) : G) * t = (n : G) := by
  have h : (n : G) ∈ ((P.refinement S).coverN (MonoidHom.id G) : Set G) := n.property
  rw [ParabolicPair.coverN_id, P.refinement_nilradicalSubgroup] at h
  obtain ⟨_, ⟨y, hy, rfl⟩, t, ht, e⟩ := h
  exact ⟨⟨y, by rw [radical, S.coverN_id]; exact hy⟩, t, ht, e⟩

private def refinedInclusion (S : ParabolicPair P.zeroLevi) :
    radical (P.refinement S) →* P.inducingSubgroup :=
  Subgroup.inclusion (by
    intro n hn
    obtain ⟨y, t, ht, e⟩ := radical_factors (S := S) ⟨n, hn⟩
    change _ = n at e
    rw [← e]
    exact P.inducingSubgroup.mul_mem
      (P.leviSubgroup_le_inducingSubgroup (y : P.zeroLeviSubgroup).property.1)
      (P.nilradicalSubgroup_le_inducingSubgroup ht))

private def innerPart (n : radical (P.refinement S)) : radical S := (radical_factors n).choose

private theorem innerPart_val (n : radical (P.refinement S)) :
    ((innerPart n : P.zeroLeviSubgroup) : G) = (P.inducingLevi (refinedInclusion S n) : G) := by
  obtain ⟨t, ht, e⟩ := (radical_factors n).choose_spec
  exact (P.inducingLevi_eq (s := refinedInclusion S n) (innerPart n : P.zeroLeviSubgroup).property.1 ht e).symm

private theorem continuous_innerPart : Continuous (innerPart (S := S)) := by
  apply continuous_induced_rng.mpr
  apply continuous_induced_rng.mpr
  change Continuous (fun n : radical (P.refinement S) => ((innerPart n : P.zeroLeviSubgroup) : G))
  simp_rw [innerPart_val]
  exact continuous_subtype_val.comp (P.continuous_inducingLevi.comp
    (continuous_subtype_val.subtype_mk _))

private theorem innerPart_mul (a b : radical (P.refinement S)) :
    innerPart (a * b) = innerPart a * innerPart b := by
  apply Subtype.ext
  apply Subtype.ext
  rw [Subgroup.coe_mul, Subgroup.coe_mul, innerPart_val, innerPart_val, innerPart_val,
    map_mul, map_mul, Subgroup.coe_mul]

private theorem quotientEquiv_symm_mk (n : radical (P.refinement S)) :
    w.quotientEquiv.symm (Quotient.mk _ n) = Quotient.mk _ (innerPart n) := by
  apply w.quotientEquiv.injective
  rw [Equiv.apply_symm_apply]
  symm
  apply Quotient.sound
  apply QuotientGroup.rightRel_apply.mpr
  change (w.rep : G)⁻¹ * ((n : G) * ((innerPart n : P.zeroLeviSubgroup) : G)⁻¹) *
    ((w.rep : G)⁻¹)⁻¹ ∈ radical (P.refinement Q)
  obtain ⟨t, ht, e⟩ := (radical_factors n).choose_spec
  change ((innerPart n : P.zeroLeviSubgroup) : G) * t = (n : G) at e
  rw [← e, inv_inv, radical, ParabolicPair.coverN_id]
  apply P.nilradicalSubgroup_le_refinement Q
  apply P.inv_mul_mul_mem_nilradicalSubgroup w.rep
  simpa only [Subgroup.coe_inv, inv_inv] using
    P.inv_mul_mul_mem_nilradicalSubgroup (innerPart n : P.zeroLeviSubgroup)⁻¹ ht

/-- The inverse of the Weyl quotient inclusion is induced by the outer Levi projection. -/
def quotientHomeomorph : w.domain ≃ₜ w.ambient.domain where
  toEquiv := w.quotientEquiv
  continuous_toFun := w.continuous_quotientEquiv
  continuous_invFun := by
    apply (leftQuotient_isOpenQuotientMap w.ambient.intersection).isQuotientMap.continuous_iff.mpr
    change Continuous (fun n : radical (P.refinement S) => w.quotientEquiv.symm (Quotient.mk _ n))
    simp_rw [quotientEquiv_symm_mk]
    exact (leftQuotient_isOpenQuotientMap w.intersection).continuous.comp continuous_innerPart

private theorem translate_innerPart (n : radical (P.refinement S)) :
    rightTranslate w.ambient.intersection n ∘ w.quotientEquiv =
      w.quotientEquiv ∘ rightTranslate w.intersection (innerPart n) := by
  funext q
  obtain ⟨z, rfl⟩ := w.quotientEquiv.symm.surjective q
  induction z using Quotient.inductionOn with
  | _ t =>
    apply w.quotientEquiv.symm.injective
    rw [Function.comp_apply, Function.comp_apply, Equiv.apply_symm_apply, Equiv.symm_apply_apply,
      rightTranslate_mk, quotientEquiv_symm_mk, quotientEquiv_symm_mk, innerPart_mul]
    rfl

variable [MeasurableSpace w.domain] [MeasurableSpace w.ambient.domain]

/-- The inner normalization of measure transported to the refined parabolics. -/
def ambientMeasure (μ : Measure w.domain) : Measure w.ambient.domain := μ.map w.quotientEquiv

variable [BorelSpace w.domain] [BorelSpace w.ambient.domain] (μ : Measure w.domain)

theorem measurePreserving_quotientEquiv :
    MeasurePreserving w.quotientEquiv μ (w.ambientMeasure μ) :=
  ⟨w.continuous_quotientEquiv.measurable, rfl⟩

theorem finite_ambientMeasure [IsFiniteMeasureOnCompacts μ] :
    IsFiniteMeasureOnCompacts (w.ambientMeasure μ) :=
  Measure.IsFiniteMeasureOnCompacts.map μ w.quotientHomeomorph

theorem ambientMeasure_right (h : ∀ n : radical S,
    MeasurePreserving (rightTranslate w.intersection n) μ μ) (n : radical (P.refinement S)) :
    MeasurePreserving (rightTranslate w.ambient.intersection n) (w.ambientMeasure μ)
      (w.ambientMeasure μ) := by
  have hm := (rightTranslate w.ambient.intersection n).measurable
  have he := w.continuous_quotientEquiv.measurable
  refine ⟨hm, ?_⟩
  rw [ambientMeasure, Measure.map_map hm he, w.translate_innerPart,
    ← Measure.map_map he (h _).measurable, (h _).map_eq]

theorem measureLaw_ambientMeasure [IsFiniteMeasureOnCompacts μ] (h : w.MeasureLaw μ) :
    w.ambient.MeasureLaw (w.ambientMeasure μ) := by
  have := w.finite_ambientMeasure μ
  exact w.ambient.measureLaw_of_right (w.ambientMeasure_right μ h.right)

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift
