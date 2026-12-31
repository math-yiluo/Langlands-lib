import Langlands.Covering.KazhdanPatterson.KPRankTwoJordanMellinConvergence
import Langlands.Covering.KazhdanPatterson.KPRankTwoJordanMellinDilation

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
private local instance : T2Space (Adeles F) := adeles_t2Space F
private local instance : SecondCountableTopology (Adeles F) := adeles_secondCountableTopology F
private local instance : LocallyCompactSpace (Adeles F) := adeles_locallyCompactSpace F
private local instance : LocallyCompactSpace (Ideles F) := Units.isClosedEmbedding_embedProduct.locallyCompactSpace
private local instance : SecondCountableTopology (Ideles F) := by
  have : SecondCountableTopology (Adeles F)ᵐᵒᵖ := MulOpposite.opHomeomorph.symm.secondCountableTopology
  exact Units.isEmbedding_embedProduct.secondCountableTopology
private local instance : MeasurableSpace (Adeles F) := borel _
private local instance : BorelSpace (Adeles F) := ⟨rfl⟩
local notation "A" => Adeles F

variable [MeasurableSpace (Ideles F)] [BorelSpace (Ideles F)]
    (μ : Measure (Ideles F)) [IsHaarMeasure μ] (χ : Ideles F →* ℂ)
local notation "M" => jordanIdeleMeasure F μ

variable {ι : Type} (S : Finset ι) (z : ι → ℂ) (τ : ι → Ideles F)
    {f g : Adeles F → ℂ} (hχ : Continuous χ) (hf : Continuous f) (hc : HasCompactSupport f)
    (he : ∀ u : Ideles F, g u.val = ∑ i ∈ S, z i * f ((τ i).val * u.val))

/-- Eigenvalue of a finite combination of dilations for the weighted Mellin functional. -/
def jordanMellinMultiplier : ℂ := ∑ i ∈ S, z i / jordanMellinFactor F χ (τ i)

include hχ hf hc he

/-- Linearity at finite height only requires the test identity on idèles. -/
theorem jordanTwistedMellin_finite_dilation (r : ℝ) :
    jordanTwistedMellin F μ χ g r = ∑ i ∈ S, z i * jordanTwistedMellin F μ χ
      (fun y => f ((τ i).val * y)) r := by
  let G (i : ι) (t : Ideles F) := z i *
    (if -(2*r) ≤ splitLog F t then χ t * f ((τ i).val * t.val) else 0)
  have hi (i : ι) : Integrable (G i) (M) := by
    have hfc : HasCompactSupport (fun y => f ((τ i).val * y)) := by
      have hh : Continuous (fun y : A => ((τ i)⁻¹).val * y) := continuous_const.mul continuous_id
      apply HasCompactSupport.of_support_subset_isCompact (hc.image hh)
      exact fun y hy => ⟨(τ i).val * y,subset_tsupport f hy,Units.inv_mul_cancel_left (τ i) y⟩
    have hfd : Continuous (fun y => f ((τ i).val * y)) := hf.comp (continuous_const.mul continuous_id)
    exact (integrable_jordanTwistedMellin F μ hχ hfd hfc r).const_mul (z i)
  calc
    _ = ∫ t, ∑ i ∈ S, G i t ∂(M) := by
      unfold jordanTwistedMellin
      apply integral_congr_ae
      filter_upwards with t
      by_cases ht : -(2*r) ≤ splitLog F t
      · simp only [G,ite_eq_left ht,he t,Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
      simp [G,ht]
    _ = _ := by
      rw [integral_finsetSum S (fun i _ => hi i)]
      exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _

/-- A finite dilation identity transports any existing Mellin limit. -/
theorem tendsto_jordanTwistedMellin_finite_dilation {a : ℂ}
    (h : Tendsto (jordanTwistedMellin F μ χ f) atTop (𝓝 a)) :
    Tendsto (jordanTwistedMellin F μ χ g) atTop (𝓝 (jordanMellinMultiplier F χ S z τ * a)) := by
  have ht (i : ι) (_ : i ∈ S) : Tendsto (fun r => z i * jordanTwistedMellin F μ χ
      (fun y => f ((τ i).val * y)) r) atTop (𝓝 (z i / jordanMellinFactor F χ (τ i) * a)) := by
    have hr : Tendsto (fun r : ℝ => r + (-(splitLog F (τ i)) / 2)) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_id
    refine ((h.comp hr).const_mul (z i / jordanMellinFactor F χ (τ i))).congr' ?_
    refine Eventually.of_forall fun r => ?_
    simp only [Function.comp_apply]
    rw [← jordanTwistedMellin_dilate,← mul_assoc,
      div_mul_cancel₀ _ (jordanMellinFactor_ne_zero F χ (τ i))]
  rw [jordanMellinMultiplier,Finset.sum_mul]
  exact (tendsto_finsetSum S ht).congr' (Eventually.of_forall fun r =>
    (jordanTwistedMellin_finite_dilation F μ χ S z τ hχ hf hc he r).symm)

theorem jordanMellinValue_finite_dilation (hn : ∀ t, ‖χ t‖ = 1)
    (hp : ∀ a, χ (diagonalUnits F a) = 1) (hχ₁ : ∃ u : (↥I), χ u.val ≠ 1)
    (hs : ∀ s, χ (splitIdele F s) = 1) (h : JordanTranslationBound F f) :
    jordanMellinValue F μ χ g = jordanMellinMultiplier F χ S z τ * jordanMellinValue F μ χ f :=
  (tendsto_jordanTwistedMellin_finite_dilation F μ χ S z τ hχ hf hc he
    (tendsto_jordanTwistedMellin F μ χ hχ hn hp hχ₁ hs hf hc h)).limUnder_eq

end Langlands.KazhdanPatterson.RankTwoMoments
