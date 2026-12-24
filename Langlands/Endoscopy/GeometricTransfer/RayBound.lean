import Langlands.Endoscopy.GeometricTransfer.RealCuspExtension
import Langlands.Endoscopy.GeometricTransfer.RayJet

/-! # Bounds for real inverse transfer factors along regular directions -/

noncomputable section
open Filter Asymptotics
open scoped Topology ContDiff
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.RealRoot

theorem norm_phase_le_one (z : ℂ) : ‖phase z‖ ≤ 1 := by
  by_cases hz : z = 0
  · simp [phase, hz]
  rw [phase, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg z),
    div_self (norm_ne_zero_iff.mpr hz)]

theorem Root.norm_inverseII_le_one (r : Root) (x : ℝ) : ‖r.inverseII x‖ ≤ 1 := by
  unfold inverseII
  split
  · exact norm_one.le
  · cases r.kind with
    | one => exact norm_phase_le_one _
    | two =>
      dsimp only
      split <;> exact norm_phase_le_one _

/-- A bound for the inverse factor on the positive germ. -/
def InverseBounded (δ : ℝ → ℂ) : Prop :=
  ∃ C : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖(δ t)⁻¹‖ ≤ C

variable {δ ε : ℝ → ℂ}

theorem InverseBounded.of_unit (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖δ t‖ = 1) :
    InverseBounded δ := by
  refine ⟨1, ?_⟩
  filter_upwards [h] with t ht
  rw [norm_inv, ht, inv_one]

theorem InverseBounded.congr (h : InverseBounded δ) (he : δ =ᶠ[𝓝[>] (0 : ℝ)] ε) :
    InverseBounded ε := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, ?_⟩
  filter_upwards [hC, he] with t ht ht'
  rwa [← ht']

theorem InverseBounded.mul (h : InverseBounded δ) (k : InverseBounded ε) :
    InverseBounded (fun t => δ t * ε t) := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨D, hD⟩ := k
  refine ⟨C * D, ?_⟩
  filter_upwards [hC, hD] with t ht hu
  rw [mul_inv, norm_mul]
  exact mul_le_mul ht hu (norm_nonneg _) ((norm_nonneg _).trans ht)

theorem InverseBounded.weight (h : InverseBounded δ) (c : ℂ) :
    (fun t => c * (δ t)⁻¹) =O[𝓝[>] (0 : ℝ)] fun _ => (1 : ℝ) := by
  obtain ⟨C, hC⟩ := h
  refine isBigO_iff.mpr ⟨‖c‖ * C, ?_⟩
  filter_upwards [hC] with t ht
  rw [norm_one, mul_one, norm_mul]
  exact mul_le_mul_of_nonneg_left ht (norm_nonneg _)

universe u v
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {R : Set E} {b : Branch.{u,v} E} {σ : E → ℂ}

theorem Branch.Chart.norm_inverse (h : b.Chart R σ) :
    ∀ᶠ x in 𝓝 (0 : E), x ∈ R → ‖(b.factor x)⁻¹‖ ≤ ‖b.imp x‖ := by
  filter_upwards [h.inverse] with x he hx
  rw [he hx, norm_mul, norm_prod]
  apply mul_le_of_le_one_right (norm_nonneg _)
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    (fun i _ => (b.root i).norm_inverseII_le_one _)

/-- Only convergence to zero and eventual regularity of the parameter curve
are needed for boundedness. -/
theorem Branch.Chart.inverseBounded (h : b.Chart R σ) (p : ℝ → E)
    (hp : Tendsto p (𝓝[>] (0 : ℝ)) (𝓝 0)) (hr : ∀ᶠ t in 𝓝[>] (0 : ℝ), p t ∈ R) :
    InverseBounded (fun t => b.factor (p t)) := by
  obtain ⟨g, hg, he⟩ := h.smooth
  have hc : ContinuousAt (fun x => ‖g x‖) 0 := hg.self_of_nhds.continuousAt.norm
  have hu : ∀ᶠ x in 𝓝 (0 : E), ‖g x‖ < ‖g 0‖ + 1 :=
    hc.eventually (gt_mem_nhds (lt_add_one _))
  refine ⟨‖g 0‖ + 1, ?_⟩
  filter_upwards [hp.eventually h.norm_inverse, hp.eventually he, hp.eventually hu, hr]
    with t h₁ h₂ h₃ h₄
  exact (h₁ h₄).trans (by rw [← h₂ h₄]; exact h₃.le)

end Langlands.Endoscopy.GeometricTransfer.RealRoot
