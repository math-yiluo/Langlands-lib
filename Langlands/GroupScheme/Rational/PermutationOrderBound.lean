import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform cancellation for permutation determinants -/

noncomputable section

open Polynomial

namespace Langlands.GroupScheme.PermutationOrder

private theorem normalized_det {r : ℕ} (σ : Equiv.Perm (Fin r)) (q : ℕ) (hq : 0 < q) :
    ((Matrix.det (q • 1 - σ.permMatrix ℤ)).natAbs : ℝ) / (q : ℝ) ^ r =
      |(σ.permMatrix ℝ).charpolyRev.eval (q : ℝ)⁻¹| := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hcast : ((Matrix.det (q • 1 - σ.permMatrix ℤ) : ℤ) : ℝ) =
      Matrix.det ((q : ℝ) • 1 - σ.permMatrix ℝ) := by
    change (Int.castRingHom ℝ) (Matrix.det (q • 1 - σ.permMatrix ℤ)) = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [Matrix.one_apply, Matrix.natCast_apply, nsmul_eq_mul]
  have heval : (σ.permMatrix ℝ).charpolyRev.eval (q : ℝ)⁻¹ =
      Matrix.det (1 - (q : ℝ)⁻¹ • σ.permMatrix ℝ) := by
    rw [Matrix.charpolyRev, ← coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    rcases eq_or_ne i j with h | h <;> simp [h] <;> split_ifs <;> simp
  have hscale : (q : ℝ) • 1 - σ.permMatrix ℝ =
      (q : ℝ) • (1 - (q : ℝ)⁻¹ • σ.permMatrix ℝ) := by
    rw [smul_sub, smul_inv_smul₀ hq'.ne']
  rw [Nat.cast_natAbs, Int.cast_abs, hcast, heval, hscale, Matrix.det_smul, Fintype.card_fin,
    abs_mul, abs_of_pos (pow_pos hq' r), div_eq_iff (pow_pos hq' r).ne', mul_comm]

private theorem bound_eval (P : ℝ[X]) :
    ∃ A : ℝ, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → |P.eval t| ≤ A := by
  refine ⟨∑ i ∈ P.support, |P.coeff i|, fun t ht ht' => ?_⟩
  rw [eval_eq_sum, Polynomial.sum_def]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul, abs_of_nonneg (pow_nonneg ht i)]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ ht ht')

private theorem cancel_linear_term {P : ℝ[X]} {m : ℕ} (h₀ : P.eval 0 = 1)
    (h₁ : P.coeff 1 = -(m : ℝ)) (d : ℕ) :
    ∃ A : ℝ, ∀ t E : ℝ, 0 ≤ t → t ≤ 1 → 0 ≤ E → E ≤ (d.factorial : ℝ) * t ^ 2 →
      |(|P.eval t| * (1 + m * t + E)) - 1| ≤ A * t ^ 2 := by
  have hdiv : X ^ 2 ∣ P * (1 + C (m : ℝ) * X) - 1 := by
    rw [X_pow_dvd_iff]
    intro i hi
    rw [mul_add, mul_one, ← mul_assoc, coeff_sub, coeff_add]
    interval_cases i
    · simp [coeff_zero_eq_eval_zero, h₀]
    · rw [coeff_mul_X, coeff_mul_C, coeff_zero_eq_eval_zero, h₀, h₁]
      simp [coeff_one]
  obtain ⟨Q, hQ⟩ := hdiv
  obtain ⟨A, hA⟩ := bound_eval Q
  obtain ⟨B, hB⟩ := bound_eval P
  refine ⟨A + B * (d.factorial : ℝ), ?_⟩
  intro t E ht ht' hE hE'
  have hid : P.eval t * (1 + m * t) - 1 = t ^ 2 * Q.eval t := by
    simpa using congrArg (Polynomial.eval t) hQ
  have hpos : 0 ≤ (1 : ℝ) + m * t + E := by positivity
  calc
    _ = |(|P.eval t * (1 + m * t + E)|) - (|(1 : ℝ)|)| := by
      rw [abs_mul, abs_of_nonneg hpos, abs_one]
    _ ≤ |P.eval t * (1 + m * t + E) - 1| := abs_abs_sub_abs_le _ _
    _ = |t ^ 2 * Q.eval t + P.eval t * E| := by rw [← hid, mul_add]; ring_nf
    _ ≤ |t ^ 2 * Q.eval t| + |P.eval t * E| := abs_add_le _ _
    _ ≤ t ^ 2 * A + B * ((d.factorial : ℝ) * t ^ 2) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg t), abs_of_nonneg hE]
      exact add_le_add (mul_le_mul_of_nonneg_left (hA _ ht ht') (sq_nonneg _))
        (mul_le_mul (hB _ ht ht') hE' hE ((abs_nonneg _).trans (hB _ ht ht')))
    _ = _ := by ring

private theorem permutation_bound (d r : ℕ) (σ : Equiv.Perm (Fin r)) :
    ∃ A : ℝ, ∀ (q : ℕ) (E : ℝ), 0 < q → 0 ≤ E → E ≤ (d.factorial : ℝ) / (q : ℝ) ^ 2 →
      |((Matrix.det (q • 1 - σ.permMatrix ℤ)).natAbs : ℝ) / (q : ℝ) ^ r *
        (1 + ((Function.fixedPoints σ).ncard : ℝ) / q + E) - 1| ≤ A / (q : ℝ) ^ 2 := by
  obtain ⟨A, hA⟩ := cancel_linear_term (P := (σ.permMatrix ℝ).charpolyRev)
    (m := (Function.fixedPoints σ).ncard) (by simp) (by rw [Matrix.coeff_charpolyRev_eq_neg_trace,
      Matrix.trace_permutation]) d
  refine ⟨A, fun q E hq hE hE' => ?_⟩
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  rw [normalized_det σ q hq, div_eq_mul_inv, div_eq_mul_inv, ← inv_pow]
  exact hA _ E (by positivity) (inv_le_one_of_one_le₀ hq') hE
    (by rwa [inv_pow, ← div_eq_mul_inv])

/-- The constant is uniform over all permutation degrees at most `d`. -/
theorem uniform_bound (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (r : ℕ), r ≤ d → ∀ (σ : Equiv.Perm (Fin r)) (q : ℕ) (E : ℝ),
      0 < q → 0 ≤ E → E ≤ (d.factorial : ℝ) / (q : ℝ) ^ 2 →
      |((Matrix.det (q • 1 - σ.permMatrix ℤ)).natAbs : ℝ) / (q : ℝ) ^ r *
        (1 + ((Function.fixedPoints σ).ncard : ℝ) / q + E) - 1| ≤ C / (q : ℝ) ^ 2 := by
  classical
  choose A hA using permutation_bound d
  let f : (Σ r : Fin (d + 1), Equiv.Perm (Fin r.val)) → ℝ := fun x => A x.1.val x.2
  obtain ⟨B, hB⟩ := (Set.finite_range f).bddAbove
  refine ⟨|B| + 1, by positivity, ?_⟩
  intro r hr σ q E hq hE hE'
  have hle : A r σ ≤ B := hB ⟨⟨⟨r, Nat.lt_succ_of_le hr⟩, σ⟩, rfl⟩
  exact (hA r σ q E hq hE hE').trans (div_le_div_of_nonneg_right
    (hle.trans ((le_abs_self B).trans (le_add_of_nonneg_right zero_le_one))) (sq_nonneg _))

end Langlands.GroupScheme.PermutationOrder
