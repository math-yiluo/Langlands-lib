import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Algebra.Polynomial.BigOperators

/-! # Entire functions of polynomial growth -/

noncomputable section

open Metric

namespace Langlands.Analysis

private theorem iteratedDeriv_eq_zero_of_growth {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {C : ℝ} (hC : 0 ≤ C) {d n : ℕ} (hnd : d < n)
    (hb : ∀ z : ℂ, 1 ≤ ‖z‖ → ‖f z‖ ≤ C * ‖z‖ ^ d) :
    iteratedDeriv n f 0 = 0 := by
  refine norm_le_zero_iff.mp (le_of_forall_gt_imp_ge_of_dense fun ε hε => ?_)
  let A := (n.factorial : ℝ) * C
  have ha : 0 ≤ A := mul_nonneg (by positivity) hC
  let r := 1 + A / ε
  have hr₁ : 1 ≤ r := le_add_of_nonneg_right (div_nonneg ha hε.le)
  have hr : 0 < r := zero_lt_one.trans_le hr₁
  have he : r ^ d * r ≤ r ^ n := by
    simpa only [pow_succ] using pow_le_pow_right₀ hr₁ (show d + 1 ≤ n from hnd)
  calc
    ‖iteratedDeriv n f 0‖ ≤ n.factorial * (C * r ^ d) / r ^ n :=
      Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hf.diffContOnCl (by
        intro z hz
        have hz' : ‖z‖ = r := by simpa [mem_sphere_iff_norm] using hz
        rw [← hz']
        exact hb z (hz'.symm ▸ hr₁))
    _ ≤ n.factorial * (C * r ^ d) / (r ^ d * r) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) he
    _ = A / r := by simp only [A, ← mul_assoc]; field_simp
    _ ≤ ε := (div_le_iff₀ hr).2 (by
      dsimp [r]
      have hAε : ε * (A / ε) = A := by field_simp
      rw [mul_add, hAε]
      linarith)

/-- A complex entire function of growth at most a power is a polynomial of at most that degree. -/
theorem exists_polynomial_of_entire_growth {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {C : ℝ} (hC : 0 ≤ C) {d : ℕ}
    (hb : ∀ z : ℂ, 1 ≤ ‖z‖ → ‖f z‖ ≤ C * ‖z‖ ^ d) :
    ∃ p : Polynomial ℂ, p.natDegree ≤ d ∧ ∀ z, p.eval z = f z := by
  let a (n : ℕ) := (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0
  let p := ∑ n ∈ Finset.range (d + 1), Polynomial.monomial n (a n)
  refine ⟨p, ?_, ?_⟩
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro i hi
    exact (Polynomial.natDegree_monomial_le _).trans
      (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  · intro z
    rw [← Complex.taylorSeries_eq_of_entire' (c := 0) (z := z) hf]
    simp only [sub_zero, p, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
    symm
    apply tsum_eq_sum
    intro n hn
    have hnd : d < n := Nat.lt_of_succ_le (Nat.le_of_not_gt fun h => hn (Finset.mem_range.mpr h))
    rw [iteratedDeriv_eq_zero_of_growth hf hC hnd hb, mul_zero, zero_mul]

end Langlands.Analysis
