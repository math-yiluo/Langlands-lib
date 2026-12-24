import Langlands.Endoscopy.GeometricTransfer.ArchChamber
import Langlands.Analysis.SmoothIteratedFDerivSymm
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Calculus.MeanValue

/-! # Decay of the derivatives of a chamber extension -/

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.RayJet
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℂ}

/-- Vanishing of the homogeneous terms up to and including order `m`. -/
def FlatThrough (f : E → ℂ) (m : ℕ) : Prop := ∀ n ≤ m, homogeneous f n = 0

theorem derivative_homogeneous (hf : ContDiffAt ℝ ∞ f 0) (n : ℕ) :
    iteratedFDeriv ℝ n (homogeneous f n) 0 = iteratedFDeriv ℝ n f 0 := by
  let a := (n.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ n f 0
  ext v
  change iteratedFDeriv ℝ n (fun x => a (fun _ => x)) 0 v = _
  rw [a.iteratedFDeriv_comp_diagonal]
  have hp (σ : Equiv.Perm (Fin n)) :
      iteratedFDeriv ℝ n f 0 (fun i => v (σ i)) = iteratedFDeriv ℝ n f 0 v :=
    Langlands.Analysis.iteratedFDeriv_comp_perm_of_contDiffAt hf (by simp) v σ
  simp only [a, smul_apply, hp, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀, one_smul]
  exact_mod_cast Nat.factorial_ne_zero n

variable {m : ℕ}

theorem FlatThrough.zero (h : FlatThrough f m) (hf : ContDiffAt ℝ ∞ f 0)
    {n : ℕ} (hn : n ≤ m) : iteratedFDeriv ℝ n f 0 = 0 := by
  rw [← derivative_homogeneous hf n, h n hn]
  simp

/-- Local bound requiring smoothness only at the point of expansion. -/
theorem FlatThrough.bound (h : FlatThrough f m) (hf : ContDiffAt ℝ ∞ f 0)
    (j r : ℕ) (hjr : j + r ≤ m + 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ x in 𝓝 (0 : E), ‖iteratedFDeriv ℝ j f x‖ ≤ M * ‖x‖ ^ r := by
  induction r generalizing j with
  | zero =>
    have hc := hf.continuousAt_iteratedFDeriv (k := j) (by simp)
    refine ⟨‖iteratedFDeriv ℝ j f 0‖ + 1, by positivity, ?_⟩
    filter_upwards [hc.norm.eventually (gt_mem_nhds (lt_add_one _))] with x hx
    simpa only [pow_zero, mul_one] using le_of_lt hx
  | succ r ih =>
    obtain ⟨M, hM, hb⟩ := ih (j + 1) (by omega)
    have hd : ∀ᶠ x in 𝓝 (0 : E), DifferentiableAt ℝ (iteratedFDeriv ℝ j f) x := by
      have hc : ContDiffAt ℝ ((j + 1 : ℕ) : ℕ∞ω) f 0 := hf.of_le (by simp)
      filter_upwards [hc.eventually (by simp)] with x hx
      exact hx.differentiableAt_iteratedFDeriv (Nat.cast_lt.mpr (Nat.lt_succ_self _))
    obtain ⟨δ, hδ, hs⟩ := Metric.mem_nhds_iff.mp (hd.and hb)
    refine ⟨M, hM, ?_⟩
    filter_upwards [ball_mem_nhds (0 : E) hδ] with x hx
    have hxδ : ‖x‖ < δ := by simpa using hx
    have hball (y : E) (hy : y ∈ closedBall (0 : E) ‖x‖) : y ∈ ball (0 : E) δ :=
      mem_ball.mpr (lt_of_le_of_lt (mem_closedBall.mp hy) hxδ)
    have hbd (y : E) (hy : y ∈ closedBall (0 : E) ‖x‖) :
        ‖fderiv ℝ (iteratedFDeriv ℝ j f) y‖ ≤ M * ‖x‖ ^ r := by
      rw [norm_fderiv_iteratedFDeriv]
      have hyx : ‖y‖ ≤ ‖x‖ := by simpa using hy
      exact (hs (hball y hy)).2.trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hyx _) hM)
    have he := (convex_closedBall (0 : E) ‖x‖).norm_image_sub_le_of_norm_fderiv_le
      (fun y hy => (hs (hball y hy)).1) hbd (mem_closedBall_self (norm_nonneg _))
      (show x ∈ closedBall (0 : E) ‖x‖ by simp)
    rwa [h.zero hf (show j ≤ m by omega), sub_zero, sub_zero, mul_assoc, ← pow_succ] at he

theorem FlatThrough.bound_ball (h : FlatThrough f m) (hf : ContDiffAt ℝ ∞ f 0)
    (j r : ℕ) (hjr : j + r ≤ m + 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x : E, ‖x‖ ≤ t →
      ‖iteratedFDeriv ℝ j f x‖ ≤ M * t ^ r := by
  obtain ⟨M, hM, hb⟩ := h.bound hf j r hjr
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hb
  refine ⟨M, hM, ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)] with t ht x hx
  have hm : x ∈ ball (0 : E) δ := by simpa using lt_of_le_of_lt hx ht
  exact (hball hm).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx _) hM)

end Langlands.Endoscopy.GeometricTransfer.RayJet
