import Langlands.Endoscopy.GeometricTransfer.ChamberMultiplier
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Simultaneous dilations of smooth multipliers -/

noncomputable section
open Filter Set Metric
open scoped ContDiff Topology
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.RayJet
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Rescale the argument of a single fixed multiplier. -/
def dilate (ψ : E → ℂ) (t : ℝ) (x : E) : ℂ := ψ (t⁻¹ • x)

/-- Agreement under linear changes of parameters survives a common rescaling. -/
theorem dilate_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ψ : E → ℂ} {φ : F → ℂ} (L : E →ₗ[ℝ] F) (h : ∀ x, ψ x = φ (L x)) (t : ℝ) (x : E) :
    dilate ψ t x = dilate φ t (L x) := by
  simp only [dilate, h, map_smul]

theorem shrinking_dilate {ψ : E → ℂ} (hsmooth : ContDiff ℝ ∞ ψ)
    (hsupp : HasCompactSupport ψ) (hone : ∀ᶠ x in 𝓝 0, ψ x = 1)
    (hoff : ∀ x, 1 ≤ ‖x‖ → ψ x = 0) : Shrinking (dilate ψ) id where
  smooth t _ := hsmooth.comp (contDiff_const.smul contDiff_id)
  one t _ := by
    have h : Tendsto (fun x : E => t⁻¹ • x) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_const_smul t⁻¹ (T := E)).tendsto (0 : E)
    exact h.eventually hone
  off t ht x hx := by
    apply hoff
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ t⁻¹), le_inv_mul_iff₀ ht, mul_one]
    exact hx.le
  growth i := by
    obtain ⟨B, hB, hb⟩ := hsupp.exists_bound_iteratedFDeriv hsmooth i
    refine ⟨B, hB, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht x
    change 0 < t at ht
    let L : E →L[ℝ] E := t⁻¹ • ContinuousLinearMap.id ℝ E
    have hL : ‖L‖ ≤ t⁻¹ := by
      rw [show L = t⁻¹ • ContinuousLinearMap.id ℝ E from rfl, norm_smul,
        Real.norm_of_nonneg (by positivity : 0 ≤ t⁻¹)]
      exact mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le
    change ‖iteratedFDeriv ℝ i (ψ ∘ L) x‖ ≤ B * (t ^ i)⁻¹
    rw [L.iteratedFDeriv_comp_right hsmooth x (WithTop.coe_le_coe.mpr le_top), ← inv_pow]
    calc
      _ ≤ ‖iteratedFDeriv ℝ i ψ (L x)‖ * ∏ _ : Fin i, ‖L‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ = ‖iteratedFDeriv ℝ i ψ (L x)‖ * ‖L‖ ^ i := by simp
      _ ≤ B * t⁻¹ ^ i := mul_le_mul (hb i le_rfl (L x))
        (pow_le_pow_left₀ (norm_nonneg _) hL i) (by positivity) hB

variable [FiniteDimensional ℝ E]

/-- A smooth complex-valued cutoff equal to one on a neighborhood of zero. -/
def unitBump (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    E → ℂ := Complex.ofRealCLM ∘ (⟨1/2, 1, by norm_num, by norm_num⟩ : ContDiffBump (0 : E))

theorem shrinking_unitBump : Shrinking (dilate (unitBump E)) id := by
  let b : ContDiffBump (0 : E) := ⟨1/2, 1, by norm_num, by norm_num⟩
  apply shrinking_dilate (ψ := Complex.ofRealCLM ∘ b)
    (Complex.ofRealCLM.contDiff.comp b.contDiff) (b.hasCompactSupport.comp_left (map_zero _))
  · filter_upwards [b.eventuallyEq_one] with x hx
    change b x = 1 at hx
    simp [hx]
  · intro x hx
    have h : b.rOut ≤ dist x 0 := by rw [dist_zero_right]; exact hx
    simp [b.zero_of_le_dist h]

end Langlands.Endoscopy.GeometricTransfer.RayJet
