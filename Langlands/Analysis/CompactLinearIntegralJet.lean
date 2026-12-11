import Langlands.Analysis.DistributionFamilyIntegral
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! # Test function jets of compact families of linear pullbacks -/

noncomputable section

open Function MeasureTheory Set TopologicalSpace
open scoped BigOperators ContDiff Distributions

set_option autoImplicit false

namespace Langlands.Analysis

variable {G X E : Type*} [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
  [CompactSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {L : G → X →L[ℝ] E}

omit [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [OpensMeasurableSpace G]
  [FiniteDimensional ℝ X] in
private theorem smoothCompactFamily_linearPullback (hL : Continuous L)
    {F : E → ℂ} (hF : ContDiff ℝ ∞ F) :
    SmoothCompactFamily (fun g x ↦ F (L g x)) := by
  refine ⟨fun g ↦ hF.comp (L g).contDiff, fun j ↦ ?_, ⟨univ, isCompact_univ, by simp⟩⟩
  let M : G × X → X →L[ℝ] E := L ∘ Prod.fst
  have hM : Continuous M := hL.comp continuous_fst
  have hY : Continuous (fun q : G × X ↦ M q q.2) := hM.clm_apply continuous_snd
  let comp := ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
    (fun _ : Fin j ↦ X) (fun _ : Fin j ↦ E) ℂ
  have hc : Continuous (fun q : G × X ↦ comp (fun _ ↦ M q)) :=
    comp.cont.comp (continuous_pi fun _ ↦ hM)
  refine (hc.clm_apply ((hF.continuous_iteratedFDeriv (by simp)).comp hY)).congr fun q ↦ ?_
  exact ((M q).iteratedFDeriv_comp_right hF q.2 (by simp)).symm

variable (ν : Measure G) [IsFiniteMeasure ν]

/-- Integrating pullbacks along a continuous compact family of linear maps
preserves smoothness. -/
theorem contDiff_compactLinearIntegral (hL : Continuous L)
    {F : E → ℂ} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun x ↦ ∫ g, F (L g x) ∂ν) :=
  contDiff_integral_family (smoothCompactFamily_linearPullback hL hF)

private theorem norm_iteratedFDeriv_compactLinearIntegral_le (hL : Continuous L)
    {K : Compacts E} (F : 𝓓_{K}(E, ℂ)) {M : ℝ} (hM : ∀ g, ‖L g‖ ≤ M)
    (x : X) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun y ↦ ∫ g, F (L g y) ∂ν) x‖ ≤
      ContDiffMapSupportedIn.seminorm ℂ E ℂ ⊤ K j F * M ^ j * ν.real univ := by
  rw [iteratedFDeriv_integral_family (smoothCompactFamily_linearPullback hL F.contDiff)]
  apply norm_integral_le_of_norm_le_const
  exact Filter.Eventually.of_forall fun g ↦ by
    rw [show (fun y ↦ F (L g y)) = (F : E → ℂ) ∘ L g from rfl,
      (L g).iteratedFDeriv_comp_right F.contDiff x (by simp)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℂ)
      (pow_le_pow_left₀ (norm_nonneg _) (hM g) _) (by positivity) (by positivity)

/-- Evaluation of a weighted angular jet of a compact linear family is a
continuous complex-linear functional of a smooth test with prescribed support. -/
def compactLinearIntegralJet (hL : Continuous L) (K : Compacts E)
    {w : X → ℂ} (hw : ContDiff ℝ ∞ w) (x : X) (j : ℕ) (v : Fin j → X) :
    𝓓_{K}(E, ℂ) →L[ℂ] ℂ := by
  let J (F : 𝓓_{K}(E, ℂ)) (y : X) := ∫ g, F (L g y) ∂ν
  have hJ (F : 𝓓_{K}(E, ℂ)) : ContDiff ℝ ∞ (J F) :=
    contDiff_compactLinearIntegral ν hL F.contDiff
  have hI (F : 𝓓_{K}(E, ℂ)) (y : X) : Integrable (fun g ↦ F (L g y)) ν :=
    (F.continuous.comp (hL.clm_apply continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let W (F : 𝓓_{K}(E, ℂ)) (y : X) := w y * J F y
  let T (F : 𝓓_{K}(E, ℂ)) := iteratedFDeriv ℝ j (W F) x v
  have hW (F : 𝓓_{K}(E, ℂ)) : ContDiffAt ℝ (j : ℕ∞ω) (W F) x :=
    ((hw.mul (hJ F)).of_le (by simp)).contDiffAt
  refine ContDiffMapSupportedIn.mkCLMtoNormedSpace ℂ T ?_ ?_ ?_
  · intro F H
    have he : W (F + H) = W F + W H := funext fun y ↦ by
      change w y * (∫ g, (F (L g y) + H (L g y)) ∂ν) = w y * J F y + w y * J H y
      rw [integral_add (hI F y) (hI H y), mul_add]
    change iteratedFDeriv ℝ j (W (F + H)) x v = T F + T H
    rw [he, iteratedFDeriv_add_apply (hW F) (hW H)]
    rfl
  · intro c F
    have he : W (c • F) = c • W F := funext fun y ↦ by
      change w y * (∫ g, c • F (L g y) ∂ν) = c • (w y * J F y)
      rw [integral_smul]
      change w y * (c * J F y) = c * (w y * J F y)
      ring
    change iteratedFDeriv ℝ j (W (c • F)) x v = c • T F
    rw [he, iteratedFDeriv_const_smul_apply (hW F)]
    rfl
  · obtain ⟨M₀, hM₀⟩ := (isCompact_range hL).isBounded.exists_norm_le
    let M := max 0 M₀
    have hM (g : G) : ‖L g‖ ≤ M := (hM₀ _ (mem_range_self g)).trans (le_max_right _ _)
    let orders := Finset.range (j + 1)
    let P := orders.sup (ContDiffMapSupportedIn.seminorm ℂ E ℂ ⊤ K)
    let c (i : ℕ) := (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i w x‖ * M ^ (j - i) * ν.real univ
    refine ⟨orders, (∑ i ∈ orders, c i) * ∏ l, ‖v l‖, by dsimp [c, M]; positivity, fun F ↦ ?_⟩
    have hbound : ‖iteratedFDeriv ℝ j (W F) x‖ ≤ (∑ i ∈ orders, c i) * P F := by
      refine (norm_iteratedFDeriv_mul_le hw (hJ F) x (by simp)).trans ?_
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i _
      have hPF : ContDiffMapSupportedIn.seminorm ℂ E ℂ ⊤ K (j - i) F ≤ P F :=
        (Finset.le_sup (f := ContDiffMapSupportedIn.seminorm ℂ E ℂ ⊤ K)
          (Finset.mem_range_succ_iff.2 (Nat.sub_le _ _))) F
      have h := (norm_iteratedFDeriv_compactLinearIntegral_le ν hL F hM x (j - i)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPF (by dsimp [M]; positivity))
          (by positivity))
      calc
        _ ≤ (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i w x‖ * (P F * M ^ (j - i) * ν.real univ) :=
          mul_le_mul_of_nonneg_left h (by positivity)
        _ = _ := by dsimp [c]; ring
    calc
      ‖T F‖ ≤ ‖iteratedFDeriv ℝ j (W F) x‖ * ∏ l, ‖v l‖ :=
        ContinuousMultilinearMap.le_opNorm _ v
      _ ≤ ((∑ i ∈ orders, c i) * P F) * ∏ l, ‖v l‖ :=
        mul_le_mul_of_nonneg_right hbound (by positivity)
      _ = _ := by ring

@[simp]
theorem compactLinearIntegralJet_apply (hL : Continuous L) {K : Compacts E}
    {w : X → ℂ} (hw : ContDiff ℝ ∞ w) (x : X) (j : ℕ) (v : Fin j → X) (F : 𝓓_{K}(E, ℂ)) :
    compactLinearIntegralJet ν hL K hw x j v F =
      iteratedFDeriv ℝ j (fun y ↦ w y * ∫ g, F (L g y) ∂ν) x v :=
  rfl

end Langlands.Analysis
