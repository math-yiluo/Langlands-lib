import Langlands.Endoscopy.CoTempered.FlagWallExchange
import Langlands.Analysis.Local.QuotientFactorizationHaar
import Langlands.Group.GL.LeviCentralQuotientMeasure
import Langlands.Representation.Plancherel.ActualCommonLeviTestAverage

/-! # Haar measure on a complement of two radicals' intersection -/

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped NNReal ENNReal
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed
open GenericIntertwining Plancherel Aubert.General Induction Plancherel.StandardIntertwining
open OrderedSubgroupFactorization Haar QuotientIntegration FlagLiftProducts
universe g
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency.types false

variable {G : Type g} [Group G] [TopologicalSpace G] {A B : Subgroup G}

/-- Literal multiplication by a closed complement on the right. -/
structure SliceChart (A B : Subgroup G) where
  X : Subgroup B
  closed : IsClosed (X : Set B)
  chart : A.subgroupOf B × X ≃ₜ B
  mul : ∀ p, chart p = p.1.val * p.2.val

namespace SliceChart
variable (D : SliceChart A B) [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {K : OpenSubgroup G} (hK : IsCompact (K : Set G))
  (hA : IsClosed (A : Set G)) (hB : IsClosed (B : Set G))
  (covA : ∀ a : A, ∃ U : OpenSubgroup A, IsCompact (U : Set A) ∧ a ∈ U)
  (covB : ∀ b : B, ∃ U : OpenSubgroup B, IsCompact (U : Set B) ∧ b ∈ U)
  (c : ℝ≥0) (hc : c ≠ 0)
attribute [local instance] domainMeasurable domainBorel
local notation "I₀" => A.subgroupOf B
local notation "μ" => subgroupCompactOpenHaar K hK B hB
local notation "μ₀" => c⁻¹ • sourceIntersectionHaar K hK A B hA hB
local notation "ξ" => flagVolume K hK A B hA hB covA covB c
local notation "q₀" => factorQuotientHomeomorph (I₀) Subtype.val D.chart D.mul

include hc in
/-- Every mass gives a two-sided Haar measure on the complementary subgroup.
The common factor absorbs the inverse scale. -/
theorem measured :
    ∃ ν : Measure D.X, ν.IsHaarMeasure ∧ ν.IsMulRightInvariant ∧
      MeasurePreserving (q₀) ν ξ ∧ MeasurePreserving D.chart ((μ₀).prod ν) μ := by
  let := hB.locallyCompactSpace
  let := D.closed.locallyCompactSpace
  have hi : IsClosed ((I₀) : Set B) := hA.preimage continuous_subtype_val
  let := hi.locallyCompactSpace
  let : SecondCountableTopology B := TopologicalSpace.Subtype.secondCountableTopology (B : Set G)
  let : SecondCountableTopology (I₀) := TopologicalSpace.Subtype.secondCountableTopology ((I₀) : Set B)
  let : SecondCountableTopology D.X := TopologicalSpace.Subtype.secondCountableTopology (D.X : Set B)
  let := sourceIntersectionHaar_rightInvariant_of_cover K hK A B hA hB covA
  let := sourceSubgroupHaar_rightInvariant_of_cover K hK B hB covB
  have hi' : IsHaarMeasure (μ₀) := IsHaarMeasure.smul _
    (ENNReal.coe_ne_zero.mpr (inv_ne_zero hc)) ENNReal.coe_ne_top
  have h := sourceQuotientMeasure_isCompatible K hK A B hA hB covA covB
  have hξ : IsCompatible (I₀) (μ) (μ₀) (ξ) := by
    simpa only [one_smul, one_div, inv_inv, flagVolume] using
      h.smul_smul (one_ne_zero : (1 : ℝ≥0) ≠ 0) (inv_ne_zero hc)
  let : (ξ).Regular := hξ.regular
  let η₀ : Measure D.X := MeasureTheory.Measure.haar
  have hη := (compactOpenCoverUnimodularity covB).2 D.X D.closed η₀
  obtain ⟨a,ha⟩ := exists_smul_map_factorQuotientHomeomorph_symm (I₀) D.X D.chart D.mul
    η₀ (ξ) hξ.right_invariant
  have e : MeasurePreserving (q₀) (a • η₀) ξ := by
    refine ⟨(q₀).continuous.measurable,?_⟩
    rw [← ha,Measure.map_map (q₀).continuous.measurable (q₀).symm.continuous.measurable,
      Homeomorph.self_comp_symm,Measure.map_id]
  have nz : a ≠ 0 := by
    intro he
    have he' := e.map_eq
    rw [he,zero_smul,Measure.map_zero] at he'
    exact hξ.nonzero he'.symm
  have hν : IsHaarMeasure (a • η₀) := IsHaarMeasure.smul _ (ENNReal.coe_ne_zero.mpr nz) ENNReal.coe_ne_top
  exact ⟨_,hν,(compactOpenCoverUnimodularity covB).2 D.X D.closed _,e,
    hξ.measurePreserving_factorProduct (I₀) D.X D.chart D.mul _ e⟩

include hc in
/-- Inversion gives the opposite multiplication order with the same measures. -/
theorem measuredBoth :
    ∃ ν : Measure D.X, ν.IsHaarMeasure ∧ ν.IsMulRightInvariant ∧
      MeasurePreserving (q₀) ν ξ ∧
      MeasurePreserving (fun p : I₀ × D.X => p.1.val * p.2.val) ((μ₀).prod ν) μ ∧
      MeasurePreserving (fun p : D.X × I₀ => p.1.val * p.2.val) (ν.prod (μ₀)) μ := by
  obtain ⟨ν,hν,rν,hq,hp⟩ := D.measured hK hA hB covA covB c hc
  let := hB.locallyCompactSpace
  let := D.closed.locallyCompactSpace
  have hi : IsClosed ((I₀) : Set B) := hA.preimage continuous_subtype_val
  let := hi.locallyCompactSpace
  let : SecondCountableTopology B := TopologicalSpace.Subtype.secondCountableTopology (B : Set G)
  let : SecondCountableTopology (I₀) := TopologicalSpace.Subtype.secondCountableTopology ((I₀) : Set B)
  let : SecondCountableTopology D.X := TopologicalSpace.Subtype.secondCountableTopology (D.X : Set B)
  let := sourceIntersectionHaar_rightInvariant_of_cover K hK A B hA hB covA
  let := sourceSubgroupHaar_rightInvariant_of_cover K hK B hB covB
  have hi' : IsHaarMeasure (μ₀) := IsHaarMeasure.smul _
    (ENNReal.coe_ne_zero.mpr (inv_ne_zero hc)) ENNReal.coe_ne_top
  let := Langlands.isInvInvariant_of_isMulRightInvariant (μ₀)
  let := Langlands.isInvInvariant_of_isMulRightInvariant (μ)
  let := Langlands.isInvInvariant_of_isMulRightInvariant ν
  refine ⟨ν,hν,rν,hq,?_,?_⟩
  · rw [← show (⇑D.chart) = _ from funext D.mul]
    exact hp
  · have hr := (measurePreserving_inv (μ)).comp (hp.comp
      (((measurePreserving_inv (μ₀)).prod (measurePreserving_inv ν)).comp
        (Measure.measurePreserving_swap : MeasurePreserving Prod.swap (ν.prod (μ₀)) ((μ₀).prod ν))))
    have he : Inv.inv ∘ D.chart ∘ Prod.map Inv.inv Inv.inv ∘ Prod.swap =
        (fun p : D.X × I₀ => p.1.val * p.2.val) := by
      funext p
      simp [Function.comp_apply,D.mul]
    rwa [he] at hr

omit [T2Space G] [SecondCountableTopology G] in
/-- The identical common measure works for the forward and reverse charts. -/
theorem swap_preserving : MeasurePreserving (ActualCommonLeviIwasawa.intersectionSwap A B) (μ₀)
    (c⁻¹ • sourceIntersectionHaar K hK B A hB hA) := by
  have h := measurePreserving_compactOpenHaarAlong K hK (intersectionAmbientHom A B)
    (intersectionAmbientHom_isClosedEmbedding A B hA hB) (intersectionAmbientHom B A)
    (intersectionAmbientHom_isClosedEmbedding B A hB hA) (ActualCommonLeviIwasawa.intersectionSwap A B) (fun _ => rfl)
  refine ⟨h.measurable,?_⟩
  rw [Measure.map_smul _ h.measurable.aemeasurable,sourceIntersectionHaar,h.map_eq]
  rfl

end SliceChart
end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed
