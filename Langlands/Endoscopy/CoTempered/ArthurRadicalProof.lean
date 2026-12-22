import Langlands.Endoscopy.CoTempered.ArthurRadical
import Langlands.Endoscopy.CoTempered.RadicalMeasureProof

/-! # Pullback of the measure on the opposite quotient -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.ReflectionAdjoint
open Aubert.General GenericIntertwining MainDiagram MeasureTheory MeasureTheory.Measure
open QuotientIntegration

universe u g

private def oppositePoint {G : Type g} [Group G] [TopologicalSpace G]
    {U N : Subgroup G} (hd : Disjoint N U) : N ≃ₜ WeylQuotient U N 1 := by
  have h : ∀ a b : N, QuotientGroup.rightRel ((movedRadical U 1).subgroupOf N) a b →
      id a = id b := by
    intro a b r
    rw [QuotientGroup.rightRel_apply] at r
    have hm : (b : G) * (a : G)⁻¹ ∈ movedRadical U 1 := r
    have hu : (b : G) * (a : G)⁻¹ ∈ U := by simpa [movedRadical] using hm
    exact Subtype.ext (mul_inv_eq_one.mp (Subgroup.disjoint_def.mp hd
      (N.mul_mem b.property (N.inv_mem a.property)) hu)).symm
  exact { toFun := fun n => Quotient.mk _ n
          invFun := Quotient.lift id h
          left_inv := fun _ => rfl
          right_inv := fun q => Quotient.inductionOn q (fun _ => rfl)
          continuous_toFun := continuous_quotient_mk'
          continuous_invFun := continuous_id.quotient_lift h }

private theorem haar_of_right {N : Type g} [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
    [LocallyCompactSpace N] [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N]
    (dn : Measure N) [dn.IsHaarMeasure] [dn.IsMulRightInvariant]
    (η : Measure N) [IsFiniteMeasureOnCompacts η] [η.IsMulRightInvariant] (hη : η ≠ 0) :
    η.IsHaarMeasure := by
  let c := haarScalarFactor η.inv dn
  have he : η.inv = c • dn := isMulLeftInvariant_eq_smul η.inv dn
  have hdn : dn.inv.IsHaarMeasure := {}
  have he' : η = c • dn.inv := calc
    η = η.inv.inv := (Measure.inv_inv η).symm
    _ = (c • dn).inv := by rw [he]
    _ = c • dn.inv := by
      change Measure.map Inv.inv (c • dn) = _
      exact Measure.map_smul c measurable_inv.aemeasurable
  have hc : c ≠ 0 := fun hc => hη (he'.trans (by rw [hc, zero_smul]))
  rw [he']
  exact IsHaarMeasure.nnreal_smul dn.inv hc

set_option maxHeartbeats 800000 in
theorem arthurRadical : ArthurRadicalStatement.{u,g} := by
  intro F _ _ _ _ _ _ _ _ _ ψ dx G _ _ _ _ P L N O R _ _ _ _ _ _ _ _ d e C U _ _ ξ _ μ μ'
    i j hd hξ hr hi hj hi' hj'
  let q := oppositePoint hd
  let η := ξ.map q.symm
  have hm : MeasurePreserving q η ξ := by
    refine ⟨q.measurable, ?_⟩
    unfold η
    rw [Measure.map_map q.measurable q.symm.measurable, q.self_comp_symm, Measure.map_id]
  have hη : η ≠ 0 := fun h => hξ (hm.map_eq.symm.trans (by rw [h, Measure.map_zero]))
  have : η.IsMulRightInvariant := by
    constructor
    intro n
    let t := rightTranslate ((movedRadical U 1).subgroupOf N) n
    have he : (fun m : N => m * n) ∘ q.symm = q.symm ∘ t := by
      funext z
      obtain ⟨a, rfl⟩ := q.surjective z
      change q.symm (q a) * n = q.symm (q (a * n))
      rw [q.symm_apply_apply, q.symm_apply_apply]
    unfold η
    rw [Measure.map_map (measurable_mul_const _) q.symm.measurable, he,
      ← Measure.map_map q.symm.measurable t.measurable, (hr n).map_eq]
  have : LocallyCompactSpace N := C.chart.locallyCompactSpace_iff.mp inferInstance
  have : SecondCountableTopology N := C.chart.symm.secondCountableTopology
  have : IsFiniteMeasureOnCompacts η := IsFiniteMeasureOnCompacts.map ξ q.symm
  obtain ⟨ha, hb, hc, _⟩ := radicalMeasure.{u,g,0,0} dx.val R C
  have hh := haar_of_right (C.volume dx.val) η hη
  refine ⟨η, hh, inferInstance, ?_, ?_, fun s h₀ h₁ => ?_⟩
  · have h := hi'.comp hm
    rwa [show i ∘ q = _ from funext hi] at h
  · have h := hj'.comp hm
    rwa [show j ∘ q = _ from funext hj] at h
  · rw [hc η s h₀ h₁]
    unfold η
    rw [q.symm.measurableEmbedding.map_apply, q.preimage_symm]
    rfl

end Langlands.Endoscopy.CoTempered.ReflectionAdjoint
