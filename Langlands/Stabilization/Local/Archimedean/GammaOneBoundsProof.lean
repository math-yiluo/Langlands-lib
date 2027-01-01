import Langlands.Stabilization.Local.Archimedean.GammaOneBounds
import Langlands.Stabilization.Local.Archimedean.GammaOneProof
import Langlands.Stabilization.Local.Archimedean.GammaOneSeriesProof
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.PSeries

/-! # Vertical bounds for the derivatives of `Γ₁`

For the single factor of Mœglin–Waldspurger IX.5.4 (5), first bound the digamma differences
by a summable majorant independent of the imaginary part. Then use Cauchy's estimate on discs
of half the prescribed distance to the poles. -/

noncomputable section

open Complex Metric

namespace Langlands.Stabilization.Local.Archimedean

/-- The distance to `-j - 2n` controls the finitely many small denominators, while the
real part gives linear growth in `n`. Both estimates hold for every index. -/
private theorem inverse_bound {B δ : ℝ} (hδ : 0 < δ) {s : ℂ} (hb : |s.re| ≤ B)
    (hs : ∀ k : ℤ, k ≠ 0 → δ ≤ ‖s - k‖) {a : ℂ} {j : ℤ} (hj : 1 ≤ j)
    (ha : 2 * a = s + j) (n : ℕ) :
    a + n ≠ 0 ∧ ‖(a + n)⁻¹‖ ≤ (1 + (B + 1) / δ) / ((n : ℝ) + 1) := by
  have hdist := hs (-j - 2 * n) (by omega)
  rw [show s - ((-j - 2 * n : ℤ) : ℂ) = 2 * (a + n) by
    push_cast
    linear_combination -ha, norm_mul, Complex.norm_ofNat] at hdist
  have hn : 0 < ‖a + n‖ := by linarith
  refine ⟨norm_pos_iff.mp hn, ?_⟩
  have hr := congrArg Complex.re ha
  simp at hr
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hnr := (le_abs_self _).trans (abs_re_le_norm (a + n))
  rw [add_re, natCast_re] at hnr
  have h1 : (n : ℝ) + 1 ≤ ‖a + n‖ + (B + 1) / 2 := by
    linarith [(abs_le.mp hb).1]
  have h2 : (B + 1) / 2 ≤ (B + 1) / δ * ‖a + n‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
    linarith [mul_le_mul_of_nonneg_left hdist
      (show 0 ≤ B + 1 by linarith [abs_nonneg s.re])]
  rw [norm_inv, ← one_div, div_le_div_iff₀ hn (by positivity)]
  linarith

private theorem digamma_bound (B δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ s : ℂ, |s.re| ≤ B → (∀ k : ℤ, k ≠ 0 → δ ≤ ‖s - k‖) →
      ‖digamma (s / 2 + 1) - digamma ((1 + s) / 2)‖ ≤ C := by
  let D := 1 + (B + 1) / δ
  have hsum : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (show 1 < 2 by decide))
  refine ⟨∑' n : ℕ, ‖(1 / 2 : ℂ)‖ * D ^ 2 * (1 / ((n : ℝ) + 1) ^ 2), fun s hb hs => ?_⟩
  let z := s / 2 + 1
  let w := (1 + s) / 2
  have hz := inverse_bound hδ hb hs (a := z) (j := 2) (by decide) (by unfold z; push_cast; ring)
  have hw := inverse_bound hδ hb hs (a := w) (j := 1) (by decide) (by unfold w; push_cast; ring)
  have hd := gammaOneSeries.1 z w
    (fun n h => (hz n).1 (by rw [h, neg_add_cancel]))
    (fun n h => (hw n).1 (by rw [h, neg_add_cancel]))
  apply hd.norm_le_of_bounded (hsum.mul_left (‖(1 / 2 : ℂ)‖ * D ^ 2)).hasSum
  intro n
  -- The separation `z - w = 1/2` gives inverse-square decay of the difference.
  have h : (w + n)⁻¹ - (z + n)⁻¹ = (1 / 2 : ℂ) * (w + n)⁻¹ * (z + n)⁻¹ := by
    field_simp [(hz n).1, (hw n).1]
    unfold z w
    ring
  rw [h, norm_mul, norm_mul]
  calc
    _ ≤ ‖(1 / 2 : ℂ)‖ * (D / ((n : ℝ) + 1)) * (D / ((n : ℝ) + 1)) := by
      gcongr
      · exact mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans (hw n).2)
      · exact (hw n).2
      · exact (hz n).2
    _ = _ := by field_simp

private theorem value_bound (B δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ s : ℂ, |s.re| ≤ B → (∀ k : ℤ, k ≠ 0 → δ ≤ ‖s - k‖) → ‖gammaOneReg s‖ ≤ C := by
  obtain ⟨C, hC⟩ := digamma_bound B δ hδ
  refine ⟨(C + C) / ‖(4 : ℂ)‖, fun s hb hs => ?_⟩
  have hm := hC (-s) (by simpa using hb) (by
    intro k hk
    rw [show -s - (k : ℂ) = -(s - ((-k : ℤ) : ℂ)) by push_cast; ring, norm_neg]
    exact hs (-k) (neg_ne_zero.mpr hk))
  rw [gammaOneReg, norm_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  rw [show digamma (s / 2 + 1) + digamma (-s / 2 + 1) - digamma ((1 + s) / 2) -
    digamma ((1 - s) / 2) = digamma (s / 2 + 1) - digamma ((1 + s) / 2) +
      (digamma (-s / 2 + 1) - digamma ((1 + -s) / 2)) by rw [sub_eq_add_neg (1 : ℂ) s]; ring]
  exact (norm_add_le _ _).trans (add_le_add (hC s hb hs) hm)

private theorem derivative_bound (B δ : ℝ) (hδ : 0 < δ) (n : ℕ) :
    ∃ C : ℝ, ∀ s : ℂ, |s.re| ≤ B → (∀ k : ℤ, k ≠ 0 → δ ≤ ‖s - k‖) →
      ‖iteratedDeriv n gammaOneReg s‖ ≤ C := by
  have hr := half_pos hδ
  obtain ⟨C, hC⟩ := value_bound (B + δ / 2) (δ / 2) hr
  refine ⟨n.factorial * C / (δ / 2) ^ n, fun s hb hs => ?_⟩
  have hnear (z : ℂ) (hz : z ∈ closedBall s (δ / 2)) (k : ℤ) (hk : k ≠ 0) :
      δ / 2 ≤ ‖z - k‖ := by
    have h := dist_triangle s z (k : ℂ)
    rw [dist_comm s z, dist_eq_norm s, dist_eq_norm z (k : ℂ)] at h
    linarith [mem_closedBall.mp hz, hs k hk]
  apply norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr
  · apply DifferentiableOn.diffContOnCl
    intro z hz
    apply AnalyticAt.differentiableAt _ |>.differentiableWithinAt
    apply gammaOne_spec.2.2.1
    intro k hk heq
    have h := hnear z (closure_ball_subset_closedBall hz) k hk
    rw [heq, sub_self, norm_zero] at h
    exact hr.not_ge h
  · intro z hz
    apply hC z _ (hnear z (sphere_subset_closedBall hz))
    have h : |(z - s).re| ≤ δ / 2 := (abs_re_le_norm _).trans (mem_sphere_iff_norm.mp hz).le
    rw [sub_re] at h
    exact abs_le.mpr (by constructor <;> linarith [(abs_le.mp h).1, (abs_le.mp h).2,
      (abs_le.mp hb).1, (abs_le.mp hb).2])

/-- Uniform bounds of every order away from the nonzero integers, and holomorphy and
bounds on the full tube over a compact set of real parts avoiding those integers. -/
theorem gammaOneBounds : GammaOneBoundsStatement := by
  refine ⟨derivative_bound, ?_⟩
  intro K hK hk
  constructor
  · intro s hs
    apply gammaOne_spec.2.2.1
    intro k hn he
    apply hk k hn
    change s.re ∈ K at hs
    simpa [he] using hs
  intro n
  let Z : Set ℝ := (Int.cast : ℤ → ℝ) '' {k : ℤ | k ≠ 0}
  have hZ : IsClosed Z := Real.isClosedEmbedding_intCast.isClosedMap _ (isClosed_discrete _)
  have hsub : K ⊆ Zᶜ := by
    rintro _ ha ⟨k, hn, rfl⟩
    exact hk k hn ha
  obtain ⟨δ, hδ, ht⟩ := hK.exists_cthickening_subset_open hZ.isOpen_compl hsub
  obtain ⟨B, hB⟩ := hK.isBounded.exists_norm_le
  obtain ⟨C, hC⟩ := derivative_bound B δ hδ n
  refine ⟨C, fun s hs => hC s (by simpa using hB _ hs) ?_⟩
  intro k hn
  by_contra! h
  have hd : dist (k : ℝ) s.re ≤ δ := by
    rw [dist_comm, Real.dist_eq]
    simpa using (abs_re_le_norm (s - k)).trans h.le
  exact ht (mem_cthickening_of_dist_le _ _ _ _ hs hd) ⟨k, hn, rfl⟩

end Langlands.Stabilization.Local.Archimedean
