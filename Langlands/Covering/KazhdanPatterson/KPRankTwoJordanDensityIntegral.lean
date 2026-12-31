import Langlands.Covering.KazhdanPatterson.KPRankTwoJordanQuantitativeTwist
import Langlands.Covering.KazhdanPatterson.KPRankTwoJordanTwistedIntegrable
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson.RankTwoMoments
open _root_.MeasureTheory _root_.MeasureTheory.Measure
open Langlands.Global Langlands.Global.NormOneIdeleClass Langlands.Global.AdelicGroupPoints
open Filter Set
open scoped _root_.Topology NNReal ENNReal Classical
variable (F : Type) [Field F] [NumberField F]
local notation "I" => normOneIdeles F
local notation "v" => IdeleAbsoluteValue.full F
private local instance : MeasurableSpace (↥(normOneIdeles F)) := borel _
private local instance : BorelSpace (↥(normOneIdeles F)) := ⟨rfl⟩
private local instance : T2Space (Adeles F) := adeles_t2Space F
private local instance : SecondCountableTopology (Adeles F) := adeles_secondCountableTopology F
private local instance : LocallyCompactSpace (Adeles F) := adeles_locallyCompactSpace F
private local instance : LocallyCompactSpace (Ideles F) := Units.isClosedEmbedding_embedProduct.locallyCompactSpace
private local instance : SecondCountableTopology (Ideles F) := by
  have : SecondCountableTopology (Adeles F)ᵐᵒᵖ := MulOpposite.opHomeomorph.symm.secondCountableTopology
  exact Units.isEmbedding_embedProduct.secondCountableTopology
private local instance : SecondCountableTopology (↥(normOneIdeles F)) :=
  TopologicalSpace.Subtype.secondCountableTopology _
private local instance : LocallyCompactSpace (↥(normOneIdeles F)) :=
  (show IsClosed (I : Set (Ideles F)) from isClosed_singleton.preimage (v).continuous).locallyCompactSpace

local notation "A" => Adeles F
local notation "Γ" => normOnePrincipal F
local notation "eF" => (Module.finrank ℚ F : ℝ)⁻¹
variable (ν : Measure (↥(normOneIdeles F))) [IsHaarMeasure ν]
    (χ : Ideles F →* ℂ) (hχ : Continuous χ) {f : Adeles F → ℂ}

/-- Integrand for the Jordan density in split and norm-one coordinates. -/
def jordanMellinKernel (f : A → ℂ) (p : ℝ × (↥I)) : ℂ :=
  ((v (splitIdele F p.1) : ℝ≥0) : ℝ) • (χ p.2.val • f (splitIdele F p.1 * p.2.val).val)

omit [IsHaarMeasure ν] in
theorem jordanMellinDensity_eq_integral (f : A → ℂ) (s : ℝ) :
    jordanMellinDensity F ν χ f s = ∫ u : I, jordanMellinKernel F χ f (s,u) ∂ν := by
  simp only [jordanMellinDensity,jordanTwistedAverage,jordanMellinKernel,integral_smul,
    Units.val_mul,jordanNormOneValue]

include hχ in
omit [IsHaarMeasure ν] in
theorem continuous_jordanMellinKernel (hf : Continuous f) :
    Continuous (jordanMellinKernel F χ f) := by
  have ht := (continuous_splitIdele F).comp (continuous_fst (Y := ↥I))
  have hu := continuous_subtype_val.comp (continuous_snd (X := ℝ) (Y := ↥I))
  have hw := NNReal.continuous_coe.comp (Units.continuous_val.comp ((v).continuous.comp ht))
  exact hw.smul ((hχ.comp hu).smul (hf.comp (Units.continuous_val.comp (ht.mul hu))))

include hχ in
/-- Above each fixed height, the kernel is supported on a compact idèle slice. -/
theorem integrableOn_jordanMellinDensity (hf : Continuous f) (hc : HasCompactSupport f) (a : ℝ) :
    IntegrableOn (jordanMellinDensity F ν χ f) (Ici a) := by
  let p : ℝ × (↥I) → Ideles F := fun x => splitIdele F x.1 * x.2.val
  let T := p ⁻¹' {t : Ideles F | t.val ∈ tsupport f ∧ a ≤ splitLog F t}
  have hT : IsCompact T := (jordanLogChart F).toHomeomorph.isClosedEmbedding.isCompact_preimage
    (isCompact_jordanIdeleSlice F hc a)
  let G := jordanMellinKernel F χ f
  have hi : Integrable (T.indicator G) ((volume : Measure ℝ).prod ν) := by
    rw [integrable_indicator_iff hT.measurableSet]
    exact (continuous_jordanMellinKernel F χ hχ hf).continuousOn.integrableOn_compact hT
  have he (s : ℝ) (u : I) : T.indicator G (s,u) = if a ≤ s then G (s,u) else 0 := by
    have hm : (s,u) ∈ T ↔ (p (s,u)).val ∈ tsupport f ∧ a ≤ s := by
      simp only [T,p,mem_preimage,mem_ofPred_eq,splitLog_mul,splitLog_splitIdele,
        splitLog_normOne,add_zero]
    simp only [indicator,hm]
    by_cases hs : a ≤ s
    · by_cases h : f (p (s,u)).val = 0
      · have hz : G (s,u) = 0 := by
          change ((v (splitIdele F s) : ℝ≥0) : ℝ) • (χ u.val • f (p (s,u)).val) = 0
          rw [h,smul_zero,smul_zero]
        simp [hz]
      have ht : (p (s,u)).val ∈ tsupport f := subset_tsupport f h
      simp [ht,hs]
    simp [hs]
  rw [← integrable_indicator_iff measurableSet_Ici]
  apply hi.integral_prod_left.congr
  filter_upwards with s
  simp_rw [he]
  by_cases hs : a ≤ s
  · rw [indicator_of_mem (show s ∈ Ici a from hs),jordanMellinDensity_eq_integral]
    simp only [ite_eq_left hs,G]
  · rw [indicator_of_notMem (show s ∉ Ici a from hs)]
    simp [hs]

include hχ in
/-- The logarithmic density is absolutely integrable for a nontrivial twist. -/
theorem integrable_jordanMellinDensity (hn : ∀ t, ‖χ t‖ = 1)
    (hp : ∀ a, χ (diagonalUnits F a) = 1) (hχ₁ : ∃ u : (↥I), χ u.val ≠ 1)
    {B : Set (↥I)} (hB : IsFundamentalDomain Γ B ν) (hν : ν B = 1)
    (hf : Continuous f) (hc : HasCompactSupport f) (h : JordanTranslationBound F f) :
    Integrable (jordanMellinDensity F ν χ f) := by
  obtain ⟨C,_,ht⟩ := eventually_jordanMellinDensity_le F ν χ hχ hn hp hχ₁ hB hν hf hc h
  obtain ⟨a,ha⟩ := eventually_atBot.mp ht
  rw [← integrableOn_univ,← Iic_union_Ici (a := a),integrableOn_union]
  refine ⟨?_,integrableOn_jordanMellinDensity F ν χ hχ hf hc a⟩
  have hd : 0 < eF := inv_pos.mpr (Nat.cast_pos.mpr Module.finrank_pos)
  have hm : StronglyMeasurable (jordanMellinDensity F ν χ f) := by
    rw [show jordanMellinDensity F ν χ f = _ from funext (jordanMellinDensity_eq_integral F ν χ f)]
    exact (continuous_jordanMellinKernel F χ hχ hf).stronglyMeasurable.integral_prod_right'
  exact ((integrableOn_exp_mul_Iic hd a).const_mul C).mono' hm.aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Iic ha)

end Langlands.KazhdanPatterson.RankTwoMoments
