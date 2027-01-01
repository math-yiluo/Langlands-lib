import Langlands.Analysis.TruncationDisplacement
import Langlands.Analysis.RadialCutoff
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! # Boundary cancellation for moving cutoffs of differentiable profiles -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Filter MeasureTheory Set
open scoped Topology InnerProductSpace

namespace Langlands.Analysis

variable {I E B : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B]

/-- A family of tails whose overlap after moving the cutoffs is given by
boundary-valued profiles on a finite interval. -/
def HasMovingProfile (w : ℝ → I → E) (f : I → ℝ → B) (A : ℝ) : Prop :=
  0 < A ∧ (∀ i, Differentiable ℝ (f i)) ∧ ∀ a ∈ Icc 0 A, ∀ c ∈ Icc 0 A, ∀ i j,
    ⟪w a i, w c j⟫_ℂ = ∫ u in max a c..A, ⟪f i u, f j u⟫_ℂ

namespace HasMovingProfile

variable {w : ℝ → I → E} {f : I → ℝ → B} {A : ℝ} (h : HasMovingProfile w f A)
include h

theorem strip_pairing {a : ℝ} (ha : a ∈ Icc 0 A) (i j : I) :
    ⟪w 0 i - w a i, w 0 j - w a j⟫_ℂ = ∫ u in (0 : ℝ)..a, ⟪f i u, f j u⟫_ℂ := by
  have h0 : (0 : ℝ) ∈ Icc 0 A := ⟨le_rfl, h.1.le⟩
  have hc := (h.2.1 i).continuous.inner (𝕜 := ℂ) (h.2.1 j).continuous
  rw [inner_sub_left, inner_sub_right, inner_sub_right, h.2.2 0 h0 0 h0,
    h.2.2 0 h0 a ha, h.2.2 a ha 0 h0, h.2.2 a ha a ha, max_self, max_eq_right ha.1,
    max_eq_left ha.1, max_self, sub_self, sub_zero, sub_eq_iff_eq_add]
  exact (intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)).symm

variable [Fintype I]
local notation "L" => Fintype.linearCombination ℂ

/-- Moving a cutoff removes exactly the squared mass of the corresponding strip. -/
theorem strip_norm_sq (x : I → ℂ) {a : ℝ} (ha : a ∈ Icc 0 A) :
    ‖L (w 0) x - L (w a) x‖ ^ 2 =
      ∫ u in (0 : ℝ)..a, ‖L (fun i => f i u) x‖ ^ 2 := by
  let p (i : I) (t : ℝ) := x i • f i t
  have hp (i : I) : Continuous (p i) := continuous_const.smul (h.2.1 i).continuous
  have hg (j : I) : Continuous (fun t => ∑ i, ⟪p i t, p j t⟫_ℂ) := by
    exact continuous_finsetSum _ fun i _ => (hp i).inner (hp j)
  have he : L (w 0) x - L (w a) x = ∑ i, x i • (w 0 i - w a i) := by
    simp only [Fintype.linearCombination_apply, smul_sub, Finset.sum_sub_distrib]
  have heq : ⟪L (w 0) x - L (w a) x, L (w 0) x - L (w a) x⟫_ℂ =
      ∫ t in (0 : ℝ)..a, ⟪∑ i, p i t, ∑ i, p i t⟫_ℂ := by
    rw [he]
    simp only [sum_inner, inner_sum]
    rw [intervalIntegral.integral_finsetSum (fun j _ => (hg j).intervalIntegrable _ _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_finsetSum
      (fun i _ => ((hp i).inner (hp j)).intervalIntegrable _ _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [p, inner_smul_left, inner_smul_right, intervalIntegral.integral_const_mul,
      h.strip_pairing ha]
  simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow, intervalIntegral.integral_ofReal, Complex.ofReal_inj] at heq
  exact heq

/-- For a combination vanishing at the initial boundary, differentiability
controls the local squared error by the cube of the strip width. -/
theorem strip_bound (x : I → ℂ) (hx : L (fun i => f i 0) x = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ a in 𝓝 (0 : ℝ), 0 ≤ a →
      ‖L (w 0) x - L (w a) x‖ ^ 2 ≤ C * a ^ 3 := by
  let g (u : ℝ) := L (fun i => f i u) x
  have hd : Differentiable ℝ g := by
    simp only [g, Fintype.linearCombination_apply]
    exact Differentiable.fun_sum fun i _ => (differentiable_const (x i)).smul (h.2.1 i)
  obtain ⟨C, hC, he⟩ := (hd 0).isBigO_sub.exists_pos
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.mp he.bound
  refine ⟨C ^ 2, by positivity, ?_⟩
  filter_upwards [gt_mem_nhds hδ, gt_mem_nhds h.1] with a ha hA
  intro ha0
  have hle (u : ℝ) (hu : u ∈ Icc 0 a) : ‖g u‖ ≤ C * a := by
    have hu' : u ∈ Metric.ball (0 : ℝ) δ := by
      simpa [Metric.mem_ball, Real.dist_eq, abs_of_nonneg hu.1] using hu.2.trans_lt ha
    have hzero : g 0 = 0 := hx
    have hu'' := hb u hu'
    simp only [hzero, sub_zero, Real.norm_eq_abs, abs_of_nonneg hu.1] at hu''
    exact hu''.trans (mul_le_mul_of_nonneg_left hu.2 hC.le)
  rw [h.strip_norm_sq x ⟨ha0, hA.le⟩]
  calc
    _ ≤ ∫ _u in (0 : ℝ)..a, (C * a) ^ 2 := intervalIntegral.integral_mono_on ha0
      ((hd.continuous.norm.pow 2).intervalIntegrable _ _) intervalIntegrable_const
      (fun u hu => pow_le_pow_left₀ (norm_nonneg _) (hle u hu) 2)
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring

/-- If moving the cutoff by a multiple of the time puts the tails in both
orthogonal complements, boundary cancellation gives negligible error. -/
theorem negligibleBoundary {S : Submodule ℂ E} {T : ℝ → E → E}
    (h0 : ∀ i, w 0 i ∈ Sᗮ) {K : ℝ} (hK : 0 ≤ K)
    (hs : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, w (K * |t|) i ∈ Sᗮ ∧
      ∀ y ∈ S, ⟪w (K * |t|) i, T t y⟫_ℂ = 0)
    (x : I → ℂ) (hx : L (fun i => f i 0) x = 0) : HasNegligibleBoundary S T (L (w 0) x) := by
  have hm (a : ℝ) (ha : ∀ i, w a i ∈ Sᗮ) : L (w a) x ∈ Sᗮ := by
    rw [Fintype.linearCombination_apply]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (ha i)
  refine ⟨hm 0 h0, fun ε hε => ?_⟩
  obtain ⟨C, -, hC⟩ := h.strip_bound x hx
  have ht : Tendsto (fun t : ℝ => C * K ^ 3 * |t|) (𝓝 0) (𝓝 0) := by
    simpa using (show ContinuousAt (fun t : ℝ => C * K ^ 3 * |t|) 0 by fun_prop).tendsto
  have hlim : Tendsto (fun t : ℝ => K * |t|) (𝓝 0) (𝓝 0) := by
    simpa using (show ContinuousAt (fun t : ℝ => K * |t|) 0 by fun_prop).tendsto
  filter_upwards [hs, ht.eventually (gt_mem_nhds (sq_pos_of_pos hε)), hlim.eventually hC]
    with t ht' hlt hCt
  refine ⟨L (w (K * |t|)) x, hm _ fun i => (ht' i).1, ?_, ?_⟩
  · intro y hy
    simp only [Fintype.linearCombination_apply, sum_inner, inner_smul_left,
      fun i => (ht' i).2 y hy, mul_zero, Finset.sum_const_zero]
  · apply le_of_sq_le_sq _ (by positivity)
    refine (hCt (mul_nonneg hK (abs_nonneg t))).trans ?_
    change C * K ^ 3 * |t| < ε ^ 2 at hlt
    rw [mul_pow ε, show C * (K * |t|) ^ 3 = C * K ^ 3 * |t| * |t| ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right hlt.le (sq_nonneg _)

end HasMovingProfile
end Langlands.Analysis
