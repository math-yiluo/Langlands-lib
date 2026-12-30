import Langlands.Endoscopy.LieGlobal.OrbitCovolume
import Langlands.Analysis.Local.QuotientOrbitalInStages
import Langlands.Analysis.Local.QuotientInStages
import Langlands.Analysis.Local.QuotientMass
import Langlands.Global.LeftCosetWeilMeasure

/-! # Finiteness from an absolutely integrable orbital summand -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Langlands.Endoscopy.LieGlobal

open QuotientIntegration Global

universe u

set_option maxHeartbeats 1000000 in
theorem orbitCovolume : OrbitCovolumeStatement.{u} := by
  intro G _ _ _ _ _ _ _ _ L C hL hC hle _ _ _ _ _ _ mG _ mC _ _
    νL νC νD hνL hνC hνD F hc hinv hi
  by_cases hne : ∃ g, F g ≠ 0
  · let : DiscreteTopology L := SetLike.isDiscrete_iff_discreteTopology.mp hL
    let : LocallyCompactSpace C := hC.locallyCompactSpace
    let : SecondCountableTopology C := TopologicalSpace.Subtype.secondCountableTopology (C : Set G)
    let := LeftCosetSpace.isFiniteMeasureOnCompacts_count L hL
    let : (Measure.count : Measure L).IsOpenPosMeasure := ⟨fun _ _ h => Measure.count_ne_zero h⟩
    have hd : IsDiscrete (L.subgroupOf C : Set C) :=
      hL.preimage continuous_subtype_val.continuousOn Subtype.val_injective
    let := LeftCosetSpace.isFiniteMeasureOnCompacts_count _ hd
    let e := HaarModulus.VectorFiltration.subgroupOfContinuousMulEquiv hle
    have hcount : Measure.map e Measure.count = Measure.count := by
      ext S hS
      have hm : Measurable e := e.continuous.measurable
      rw [Measure.map_apply hm hS, Measure.count_apply (hS.preimage hm), Measure.count_apply hS,
        ← e.injective.encard_image, Set.image_preimage_eq _ e.surjective]
    let U := descend L F (descend_invariant_of_le hle hinv)
    let V := descend C F hinv
    have hU : Continuous U :=
      (leftQuotient_isOpenQuotientMap L).isQuotientMap.continuous_iff.mpr hc
    have hV : Continuous V :=
      (leftQuotient_isOpenQuotientMap C).isQuotientMap.continuous_iff.mpr hc
    have eL : (fun p : LeftQuotient L => F p.out) = U :=
      funext fun p => congrArg U (Quotient.out_eq p)
    have eC : (fun p : LeftQuotient C => F p.out) = V :=
      funext fun p => congrArg V (Quotient.out_eq p)
    rw [eL] at hi
    have hf : νD Set.univ ≠ ⊤ := by
      have he := hνL.lintegral_in_stages (L.isClosed_of_isDiscrete hL) hC hle hcount hνC hνD
        (fun p => ‖U p‖ₑ) hU.measurable.enorm (fun q => ‖V q‖ₑ * νD Set.univ) (by
          intro g
          rw [← lintegral_const]
          apply lintegral_congr
          intro q
          obtain ⟨c, rfl⟩ := Quotient.exists_rep q
          change ‖F g‖ₑ = ‖F (c.val * g)‖ₑ
          rw [hinv])
      rw [lintegral_mul_const _ hV.measurable.enorm] at he
      have hpos : (∫⁻ q, ‖V q‖ₑ ∂νC) ≠ 0 := by
        let := hνC.isOpenPosMeasure
        intro hz
        have hzero : V =ᵐ[νC] 0 := by
          filter_upwards [(lintegral_eq_zero_iff hV.measurable.enorm).mp hz] with q hq
          exact enorm_eq_zero.mp hq
        obtain ⟨g, hg⟩ := hne
        exact hg (congrFun (Measure.eq_of_ae_eq hzero hV continuous_const) (leftQuotientMap C g))
      intro ht
      rw [ht, ENNReal.mul_top hpos] at he
      exact hi.hasFiniteIntegral.ne he
    rw [eL, eC]
    obtain ⟨hiff, he⟩ := hνL.integral_descend_stages hC hle hνC hνD hf F hc.measurable hinv
    exact ⟨fun _ => hf, hiff.mp hi, he⟩
  · push Not at hne
    simp [hne]

end Langlands.Endoscopy.LieGlobal
