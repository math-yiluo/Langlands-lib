import Langlands.Covering.KazhdanPatterson.KPRankTwoJordanDensityIntegral
import Langlands.Covering.KazhdanPatterson.KPRankTwoJordanShiftLimit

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
variable [MeasurableSpace (Ideles F)] [BorelSpace (Ideles F)]
    (μ : Measure (Ideles F)) [IsHaarMeasure μ]
    (ν : Measure (↥(normOneIdeles F))) [IsHaarMeasure ν]
local notation "M" => jordanIdeleMeasure F μ

/-- The limiting twisted Jordan value, used under the convergence hypotheses below. -/
def jordanMellinValue (χ : Ideles F →* ℂ) (f : A → ℂ) : ℂ :=
  limUnder atTop (jordanTwistedMellin F μ χ f)

theorem integrable_jordanTwistedMellin {χ : Ideles F →* ℂ} (hχ : Continuous χ)
    {f : A → ℂ} (hf : Continuous f) (hc : HasCompactSupport f) (r : ℝ) :
    Integrable (fun t : Ideles F => if -(2*r) ≤ splitLog F t then χ t * f t.val else 0) (M) := by
  have : IsLocallyFiniteMeasure (M) :=
    IsLocallyFiniteMeasure.withDensity_coe (Units.continuous_val.comp (v).continuous)
  let T := {t : Ideles F | t.val ∈ tsupport f ∧ -(2*r) ≤ splitLog F t}
  have hT : IsCompact T := isCompact_jordanIdeleSlice F hc _
  have hg : Continuous (fun t : Ideles F => χ t * f t.val) := hχ.mul (hf.comp Units.continuous_val)
  have hi : Integrable (T.indicator (fun t => χ t * f t.val)) (M) :=
    (integrable_indicator_iff hT.measurableSet).mpr (hg.continuousOn.integrableOn_compact hT)
  apply hi.congr
  filter_upwards with t
  by_cases h : f t.val = 0
  · simp [indicator,h]
  simp [T,indicator,subset_tsupport f h]

/-- A single positive Haar constant converts all the truncated integrals into
cutoffs of their log densities when the character is trivial on the split section. -/
theorem exists_jordanTwistedMellin_integral : ∃ c : ℝ≥0, 0 < c ∧
    ∀ χ : Ideles F →* ℂ, Continuous χ → (∀ s, χ (splitIdele F s) = 1) → ∀ f : A → ℂ,
      Continuous f → HasCompactSupport f → ∀ r : ℝ, jordanTwistedMellin F μ χ f r =
        (c : ℂ) * ∫ s : ℝ, (Ici (-(2*r))).indicator (jordanMellinDensity F ν χ f) s := by
  obtain ⟨c,hc,he⟩ := exists_jordanIdeleMeasure_logIntegral F μ ν
  refine ⟨c,hc,fun χ hχ hs f hf hf' r => ?_⟩
  rw [jordanTwistedMellin,he _ (integrable_jordanTwistedMellin F μ hχ hf hf' r) 0]
  congr 1
  apply integral_congr_ae
  filter_upwards with s
  by_cases h : -(2*r) ≤ s <;>
    simp [indicator,h,jordanMellinDensity,jordanTwistedAverage,splitLog_mul,splitLog_normOne,
      splitLog_splitIdele,map_mul,hs,jordanNormOneValue,Units.val_mul,smul_eq_mul]

private theorem tendsto_cutoff_integral {g : ℝ → ℂ} (hg : Integrable g) :
    Tendsto (fun r : ℝ => ∫ s : ℝ, (Ici (-(2*r))).indicator g s) atTop (𝓝 (∫ s, g s)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun s => ‖g s‖) ?_ ?_ hg.norm ?_
  · exact Eventually.of_forall fun r => (hg.indicator measurableSet_Ici).aestronglyMeasurable
  · refine Eventually.of_forall fun r => Eventually.of_forall fun s => ?_
    by_cases h : s ∈ Ici (-(2*r)) <;> simp [indicator,h]
  · refine Eventually.of_forall fun s => tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (-s/2)] with r hr
    exact (indicator_of_mem (show s ∈ Ici (-(2*r)) from by change -(2*r) ≤ s; linarith) g).symm

/-- Convergence of the complete character-weighted cutoff by dominated convergence
on the log axis. The constant is independent of both test and character. -/
theorem exists_jordanMellinLimit_integral {B : Set (↥I)} (hB : IsFundamentalDomain Γ B ν)
    (hν : ν B = 1) : ∃ c : ℝ≥0, 0 < c ∧ ∀ χ : Ideles F →* ℂ, Continuous χ → (∀ t, ‖χ t‖ = 1) →
      (∀ a, χ (diagonalUnits F a) = 1) → (∃ u : (↥I), χ u.val ≠ 1) →
      (∀ s, χ (splitIdele F s) = 1) → ∀ f : A → ℂ, Continuous f → HasCompactSupport f →
      JordanTranslationBound F f → Tendsto (jordanTwistedMellin F μ χ f) atTop
        (𝓝 ((c : ℂ) * ∫ s, jordanMellinDensity F ν χ f s)) := by
  obtain ⟨c,hc,he⟩ := exists_jordanTwistedMellin_integral F μ ν
  refine ⟨c,hc,fun χ hχ hn hp hχ₁ hs f hf hf' h => ?_⟩
  have hi := integrable_jordanMellinDensity F ν χ hχ hn hp hχ₁ hB hν hf hf' h
  exact ((tendsto_cutoff_integral hi).const_mul (c : ℂ)).congr'
    (Eventually.of_forall fun r => (he χ hχ hs f hf hf' r).symm)

theorem tendsto_jordanTwistedMellin (χ : Ideles F →* ℂ) (hχ : Continuous χ)
    (hn : ∀ t, ‖χ t‖ = 1) (hp : ∀ a, χ (diagonalUnits F a) = 1)
    (hχ₁ : ∃ u : (↥I), χ u.val ≠ 1) (hs : ∀ s, χ (splitIdele F s) = 1)
    {f : A → ℂ} (hf : Continuous f) (hc : HasCompactSupport f) (h : JordanTranslationBound F f) :
    Tendsto (jordanTwistedMellin F μ χ f) atTop (𝓝 (jordanMellinValue F μ χ f)) := by
  obtain ⟨ν,B,_,hB,hν⟩ := exists_jordanNormOneHaar F
  obtain ⟨c,_,ht⟩ := exists_jordanMellinLimit_integral F μ ν hB hν
  exact tendsto_nhds_limUnder ⟨_,ht χ hχ hn hp hχ₁ hs f hf hc h⟩

end Langlands.KazhdanPatterson.RankTwoMoments
