import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Normed.Group.Bounded

/-! # Localizing convergence in uniform derivative seminorms -/

set_option autoImplicit false
noncomputable section

namespace Langlands.Analysis

open Filter
open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U S : Set E} {f : E → ℂ} {g : ℕ → E → ℂ}

/-- Convergence to zero in the uniform norms of the first finitely many
derivatives, for each finite order. -/
def VanishingDerivativesOn (g : ℕ → E → ℂ) (S : Set E) : Prop :=
  ∀ N : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
    ∀ j ≤ N, ∀ x ∈ S, ‖iteratedFDeriv ℝ j (g k) x‖ ≤ ε

private theorem cutoff_smooth (hU : IsOpen U) (hf : ContDiff ℝ ∞ f)
    (ht : tsupport f ⊆ U) {a : E → ℂ} (ha : ContDiffOn ℝ ∞ a (U ∩ S)) :
    ContDiffOn ℝ ∞ (fun x => f x * a x) S := by
  intro x hx
  by_cases hu : x ∈ U
  · exact (hf.contDiffWithinAt.mul ((ha x ⟨hu,hx⟩).mono_of_mem_nhdsWithin
      (inter_mem (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hu)) self_mem_nhdsWithin)))
  · have hz : (fun y => f y * a y) =ᶠ[𝓝 x] fun _ => (0 : ℂ) := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (mt (@ht x) hu)] with y hy
      exact mul_eq_zero_of_left hy _
    exact (contDiffAt_const.congr_of_eventuallyEq hz).contDiffWithinAt

private theorem cutoff_vanish_order (hU : IsOpen U) (hS : IsOpen S)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (ht : tsupport f ⊆ U)
    (hg : ∀ k, ContDiffOn ℝ ∞ (g k) (U ∩ S)) (hl : VanishingDerivativesOn g (U ∩ S))
    (j : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k in atTop, ∀ x ∈ S, ‖iteratedFDeriv ℝ j (fun y => f y * g k y) x‖ ≤ ε := by
  let C (x : E) := ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖
  have hC : Continuous C := continuous_finsetSum _ fun i _ =>
    continuous_const.mul (hf.continuous_iteratedFDeriv (by simp)).norm
  obtain ⟨M,hM⟩ := (show IsCompact (tsupport f) from hc).exists_bound_of_continuousOn
    hC.continuousOn
  have hm : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  filter_upwards [hl j (ε / max M 1) (div_pos he hm)] with k hk
  intro x hx
  by_cases hxt : x ∈ tsupport f
  · have hs := hU.inter hS
    have hx' : x ∈ U ∩ S := ⟨ht hxt,hx⟩
    have hb := norm_iteratedFDerivWithin_mul_le hf.contDiffOn (hg k) hs.uniqueDiffOn hx'
      (n := j) (by simp)
    simp only [iteratedFDerivWithin_of_isOpen _ hs hx'] at hb
    apply hb.trans
    calc
      _ ≤ C x * (ε / max M 1) := by
        unfold C
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
          (hk (j-i) (Nat.sub_le _ _) x hx') (by positivity)
      _ ≤ max M 1 * (ε / max M 1) := mul_le_mul_of_nonneg_right
        ((le_abs_self _).trans ((hM x hxt).trans (le_max_left _ _))) (div_pos he hm).le
      _ = ε := mul_div_cancel₀ _ hm.ne'
  · have hn : x ∉ tsupport (fun y => f y * g k y) := fun h => hxt (tsupport_mul_subset_left h)
    have hz : iteratedFDeriv ℝ j (fun y => f y * g k y) x = 0 :=
      Classical.byContradiction fun h => hn (support_iteratedFDeriv_subset j h)
    rw [hz, norm_zero]
    exact he.le

/-- A compactly supported smooth multiplier extends convergence on `U ∩ S`
to convergence on `S` when its closed support lies inside `U`. -/
theorem VanishingDerivativesOn.cutoff (hl : VanishingDerivativesOn g (U ∩ S))
    (hU : IsOpen U) (hS : IsOpen S) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (ht : tsupport f ⊆ U) (hg : ∀ k, ContDiffOn ℝ ∞ (g k) (U ∩ S)) :
    (∀ k, ContDiffOn ℝ ∞ (fun x => f x * g k x) S) ∧
      VanishingDerivativesOn (fun k x => f x * g k x) S := by
  refine ⟨fun k => cutoff_smooth hU hf ht (hg k), ?_⟩
  intro N ε he
  exact (eventually_all_finite (Set.finite_Iic N)).mpr fun j _ =>
    cutoff_vanish_order hU hS hf hc ht hg hl j he

end Langlands.Analysis
