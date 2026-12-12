import Langlands.Representation.RealReductive.CasimirMultiplier
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Normalized shrinking Casimir profiles -/

noncomputable section

open Filter Function MeasureTheory
open scoped ContDiff Convolution Topology

set_option autoImplicit false

namespace Langlands.RealReductive.CasimirMultiplier

/-- Multiply a profile by the inverse of its transform at `w`, keeping its radius. -/
def normalizeAt (α : CasimirMultiplier) (w : ℂ) : CasimirMultiplier where
  profile x := (α.transform w)⁻¹ * α.profile x
  radius := α.radius
  radius_nonneg := α.radius_nonneg
  contDiff_profile := contDiff_const.mul α.contDiff_profile
  profile_neg x := by rw [α.profile_neg x]
  support_profile_subset := fun _ hx =>
    α.support_profile_subset (right_ne_zero_of_mul hx)

theorem transform_normalizeAt (α : CasimirMultiplier) (w z : ℂ) :
    (α.normalizeAt w).transform z = (α.transform w)⁻¹ * α.transform z := by
  unfold transform
  simp only [normalizeAt, mul_assoc]
  exact integral_const_mul _ _

private def ofBump (b : ContDiffBump (0 : ℝ)) : CasimirMultiplier where
  profile x := b.normed volume x
  radius := b.rOut
  radius_nonneg := b.rOut_pos.le
  contDiff_profile := Complex.ofRealCLM.contDiff.comp b.contDiff_normed
  profile_neg x := by rw [b.normed_neg]
  support_profile_subset := by
    intro x hx
    have hb : x ∈ support (b.normed volume) := by
      intro hz
      exact hx (by simp [hz])
    rw [b.support_normed_eq, Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hb
    exact ⟨hb.1.le, hb.2.le⟩

private theorem tendsto_integral_ofBump {b : ℕ → ContDiffBump (0 : ℝ)}
    (hb : Tendsto (fun j => (b j).rOut) atTop (𝓝 0)) {F : ℝ → ℂ} (hF : Continuous F) :
    Tendsto (fun j => ∫ t : ℝ, (ofBump (b j)).profile t * F t) atTop (𝓝 (F 0)) := by
  have h := ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume)
    hb (hF.comp continuous_neg) (0 : ℝ)
  simpa only [convolution_def, ContinuousLinearMap.lsmul_apply, comp_apply, zero_sub, neg_neg,
    neg_zero, ofBump, Complex.real_smul] using h

/-- There are smooth even profiles with radii tending to zero whose transforms at `w` are all
one. Their integrals against continuous functions converge to evaluation at zero. -/
theorem exists_normalized_shrinkingProfiles (w : ℂ) :
    ∃ α : ℕ → CasimirMultiplier,
      Tendsto (fun j => (α j).radius) atTop (𝓝 0) ∧
      (∀ j, (α j).transform w = 1) ∧
      ∀ F : ℝ → ℂ, Continuous F →
        Tendsto (fun j => ∫ t : ℝ, (α j).profile t * F t) atTop (𝓝 (F 0)) := by
  let r (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
  have hr (j : ℕ) : 0 < r j := by dsimp [r]; positivity
  let b (j : ℕ) : ContDiffBump (0 : ℝ) := ⟨r j / 2, r j, half_pos (hr j), half_lt_self (hr j)⟩
  have hb : Tendsto (fun j => (b j).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have he : Continuous (fun t : ℝ => Complex.exp (w ^ (1 / 2 : ℂ) * t)) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hw : Tendsto (fun j => (ofBump (b j)).transform w) atTop (𝓝 1) := by
    simpa [transform] using tendsto_integral_ofBump hb he
  obtain ⟨n, hn⟩ := eventually_atTop.mp (hw.eventually_ne (by simp : (1 : ℂ) ≠ 0))
  let β (j : ℕ) := ofBump (b (j + n))
  refine ⟨fun j => (β j).normalizeAt w, hb.comp (tendsto_add_atTop_nat n), fun j => ?_, ?_⟩
  · rw [transform_normalizeAt, inv_mul_cancel₀ (hn (j + n) (Nat.le_add_left _ _))]
  · intro F hF
    have hi : Tendsto (fun j => ((β j).transform w)⁻¹) atTop (𝓝 1) := by
      simpa only [inv_one, β, comp_apply] using
        (hw.comp (tendsto_add_atTop_nat n)).inv₀ (by simp)
    have hF' := (tendsto_integral_ofBump hb hF).comp (tendsto_add_atTop_nat n)
    simpa only [normalizeAt, mul_assoc, integral_const_mul, one_mul, β, comp_apply] using
      hi.mul hF'

end Langlands.RealReductive.CasimirMultiplier
