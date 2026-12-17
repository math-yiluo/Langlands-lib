import Langlands.Covering.KazhdanPatterson.KPRankTwoConvolutionLineSample
import Langlands.Covering.KazhdanPatterson.KPRankTwoPoleTail

noncomputable section
open scoped InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 700000

namespace Langlands.KazhdanPatterson.RankTwoMoments

/-- A common square-summable bound on vector norms at zero and on the
norms of difference quotients based there for parameters in `[-1,1]`. -/
def VectorSquareLocal {I E : Type*} [NormedAddCommGroup E] (u : I → ℝ → E) : Prop :=
  ∃ B : I → ℝ, Summable (fun i => B i ^ 2) ∧ ∀ i, ‖u i 0‖ ≤ B i ∧
    ∀ t, |t| ≤ 1 → ‖u i t - u i 0‖ ≤ B i * |t|

variable {I E : Type*} [NormedAddCommGroup E]

section Addition
variable {u v : I → ℝ → E}

theorem VectorSquareLocal.add (hu : VectorSquareLocal u) (hv : VectorSquareLocal v) :
    VectorSquareLocal (fun i t => u i t + v i t) := by
  obtain ⟨B,hB,hb⟩ := hu
  obtain ⟨C,hC,hc⟩ := hv
  refine ⟨fun i => B i + C i, ?_, fun i => ⟨(norm_add_le _ _).trans
    (add_le_add (hb i).1 (hc i).1), fun t ht => ?_⟩⟩
  · refine Summable.of_nonneg_of_le (fun i => sq_nonneg _) ?_ ((hB.add hC).mul_left 2)
    intro i
    dsimp
    nlinarith [sq_nonneg (B i - C i)]
  · dsimp only
    rw [add_sub_add_comm, add_mul]
    exact (norm_add_le _ _).trans (add_le_add ((hb i).2 t ht) ((hc i).2 t ht))

theorem VectorSquareLocal.sum {J : Type*} (s : Finset J) {f : J → I → ℝ → E}
    (h : ∀ j, VectorSquareLocal (f j)) : VectorSquareLocal (fun i t => ∑ j ∈ s, f j i t) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0, by simp, by simp⟩
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j).add ih

end Addition

private theorem local_norm_le {u : ℝ → E} {B : ℝ} (h₀ : ‖u 0‖ ≤ B)
    (h : ∀ t, |t| ≤ 1 → ‖u t - u 0‖ ≤ B * |t|) (t : ℝ) (ht : |t| ≤ 1) : ‖u t‖ ≤ 2 * B := by
  have hb : 0 ≤ B := (norm_nonneg _).trans h₀
  have hd := (h t ht).trans (mul_le_of_le_one_right hb ht)
  linarith [norm_sub_norm_le (u t) (u 0)]

/-- Multiplication by one smooth factor common to all the indices. -/
theorem SquareLocal.mul_contDiff {u : I → ℝ → ℂ} (hu : SquareLocal u)
    {a : ℝ → ℂ} (ha : ContDiff ℝ 1 a) : SquareLocal (fun i t => u i t * a t) := by
  obtain ⟨B,hB,hb⟩ := hu
  obtain ⟨L,hL⟩ := ha.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_Icc (-1 : ℝ) 1) isCompact_Icc
  let C := 2 * (L : ℝ) + ‖a 0‖
  refine ⟨fun i => B i * C, by simpa only [mul_pow] using hB.mul_right (C ^ 2), fun i => ?_⟩
  have hn : 0 ≤ B i := (norm_nonneg _).trans (hb i).1
  constructor
  · rw [norm_mul]
    exact mul_le_mul (hb i).1 (le_add_of_nonneg_left (by positivity)) (norm_nonneg _) hn
  · intro t ht
    have hl : ‖a t - a 0‖ ≤ (L : ℝ) * |t| := by
      simpa [dist_eq_norm, Real.norm_eq_abs] using hL.dist_le_mul t (abs_le.mp ht) 0 (by simp)
    rw [show u i t * a t - u i 0 * a 0 = u i t * (a t - a 0) + (u i t - u i 0) * a 0 by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    refine (add_le_add (mul_le_mul (local_norm_le (hb i).1 (hb i).2 t ht) hl (norm_nonneg _)
      (by positivity)) (mul_le_mul_of_nonneg_right ((hb i).2 t ht) (norm_nonneg _))).trans_eq ?_
    unfold C
    ring

/-- Uniformly bounded vectors can depend on the index. -/
theorem SquareLocal.smul_bounded [NormedSpace ℂ E] {u : I → ℝ → ℂ} (hu : SquareLocal u)
    (v : I → E) {M : ℝ} (hv : ∀ i, ‖v i‖ ≤ M) : VectorSquareLocal (fun i t => u i t • v i) := by
  obtain ⟨B,hB,hb⟩ := hu
  refine ⟨fun i => B i * M, by simpa only [mul_pow] using hB.mul_right (M ^ 2), fun i => ?_⟩
  have hn : 0 ≤ B i := (norm_nonneg _).trans (hb i).1
  constructor
  · rw [norm_smul]
    exact mul_le_mul (hb i).1 (hv i) (norm_nonneg _) hn
  · intro t ht
    rw [← sub_smul, norm_smul, mul_right_comm (B i)]
    exact mul_le_mul ((hb i).2 t ht) (hv i) (norm_nonneg _) (by positivity)

/-- The inner products have absolutely summable values at zero and a summable
majorant for their difference quotients. -/
theorem VectorSquareLocal.inner {J : Type} [InnerProductSpace ℂ E] {u v : J → ℝ → E}
    (hu : VectorSquareLocal u) (hv : VectorSquareLocal v) (c : ℂ) :
    PoleLocal (fun i t => c * ⟪u i t, v i t⟫_ℂ) := by
  obtain ⟨B,hB,hb⟩ := hu
  obtain ⟨C,hC,hc⟩ := hv
  have hbn (i) : 0 ≤ B i := (norm_nonneg _).trans (hb i).1
  have hcn (i) : 0 ≤ C i := (norm_nonneg _).trans (hc i).1
  have hs : Summable (fun i => B i * C i) := by
    refine Summable.of_nonneg_of_le (fun i => mul_nonneg (hbn i) (hcn i)) ?_ (hB.add hC)
    intro i
    nlinarith [sq_nonneg (B i - C i)]
  refine ⟨?_, fun i => 3 * ‖c‖ * (B i * C i), hs.mul_left _, fun i t ht => ?_⟩
  · refine Summable.of_norm_bounded (hs.mul_left ‖c‖) fun i => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
      (mul_le_mul (hb i).1 (hc i).1 (norm_nonneg _) (hbn i))) (norm_nonneg _)
  · rw [← mul_sub, norm_mul, show ⟪u i t, v i t⟫_ℂ - ⟪u i 0, v i 0⟫_ℂ =
        ⟪u i t - u i 0, v i t⟫_ℂ + ⟪u i 0, v i t - v i 0⟫_ℂ by
          rw [inner_sub_left, inner_sub_right]; ring]
    have h₁ := (norm_inner_le_norm (𝕜 := ℂ) (u i t - u i 0) (v i t)).trans
      (mul_le_mul ((hb i).2 t ht) (local_norm_le (hc i).1 (hc i).2 t ht) (norm_nonneg _)
        (mul_nonneg (hbn i) (abs_nonneg _)))
    have h₂ := (norm_inner_le_norm (𝕜 := ℂ) (u i 0) (v i t - v i 0)).trans
      (mul_le_mul (hb i).1 ((hc i).2 t ht) (norm_nonneg _) (hbn i))
    exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add h₁ h₂))
      (norm_nonneg c)).trans_eq (by ring)

end Langlands.KazhdanPatterson.RankTwoMoments
