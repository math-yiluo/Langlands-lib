import Langlands.Analysis.ComplexPolynomialNonvanishing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.Data.Nat.Choose.Bounds

/-! # Polynomial growth of the coefficients of monic factors -/

noncomputable section

open Finset

namespace Langlands.Analysis

private theorem norm_mvPolynomial_eval_le {ι : Type*} [Fintype ι]
    (p : MvPolynomial ι ℂ) (x : ι → ℂ) :
    ‖p.eval x‖ ≤ (∑ m ∈ p.support, ‖p.coeff m‖) * max 1 ‖x‖ ^ p.totalDegree := by
  let B := max 1 ‖x‖
  have hB : 1 ≤ B := le_max_left _ _
  rw [MvPolynomial.eval_eq]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro m hm
  rw [norm_mul, norm_prod]
  simp only [norm_pow]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc
    ∏ j ∈ m.support, ‖x j‖ ^ m j ≤ ∏ j ∈ m.support, B ^ m j :=
      Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun j _ =>
        pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm x j).trans (le_max_right _ _)) _)
    _ = B ^ m.sum (fun _ e => e) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ B ^ p.totalDegree := pow_le_pow_right₀ hB (MvPolynomial.le_totalDegree hm)

private theorem norm_coeff_le_of_monic_factor {p q r : Polynomial ℂ}
    (hq : q.Monic) (hr : r.Monic) (h : q * r = p) (i : ℕ) :
    ‖q.coeff i‖ ≤ (2 : ℝ) ^ p.natDegree * (p.sum fun _ z => ‖z‖) := by
  have hm : 1 ≤ r.mahlerMeasure :=
    r.one_le_mahlerMeasure_of_one_le_norm_leadingCoeff (by simp [hr.leadingCoeff])
  have hd : q.natDegree ≤ p.natDegree := by
    rw [← h, Polynomial.natDegree_mul hq.ne_zero hr.ne_zero]
    exact Nat.le_add_right _ _
  have hi : (q.natDegree.choose i : ℝ) ≤ 2 ^ p.natDegree := by
    exact_mod_cast (Nat.choose_le_two_pow q.natDegree i).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) hd)
  calc
    ‖q.coeff i‖ ≤ (q.natDegree.choose i : ℝ) * (q * r).mahlerMeasure :=
      Polynomial.norm_coeff_le_choose_mul_mahlerMeasure_of_one_le_mahlerMeasure i q r hm
    _ ≤ (2 : ℝ) ^ p.natDegree * p.mahlerMeasure := by
      rw [h]
      exact mul_le_mul_of_nonneg_right hi p.mahlerMeasure_nonneg
    _ ≤ (2 : ℝ) ^ p.natDegree * (p.sum fun _ z => ‖z‖) :=
      mul_le_mul_of_nonneg_left p.mahlerMeasure_le_sum_norm_coeff (by positivity)

/-- Every monic factor of a specialized monic polynomial has coefficients with
one polynomial growth bound in the parameters, uniform in the factor. -/
theorem exists_monicFactor_coeff_growth {ι : Type*} [Fintype ι]
    (P : Polynomial (MvPolynomial ι ℂ)) (hP : P.Monic) :
    ∃ (d : ℕ) (A : ℝ), 0 ≤ A ∧ ∀ (x : ι → ℂ) (q r : Polynomial ℂ),
      q.Monic → r.Monic → q * r = P.map (MvPolynomial.eval x) →
        ∀ i, ‖q.coeff i‖ ≤ A * max 1 ‖x‖ ^ d := by
  let S := Finset.range (P.natDegree + 1)
  let d := S.sup fun j => (P.coeff j).totalDegree
  let A (j : ℕ) := ∑ m ∈ (P.coeff j).support, ‖(P.coeff j).coeff m‖
  have hA (j : ℕ) : 0 ≤ A j := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨d, 2 ^ P.natDegree * ∑ j ∈ S, A j, by positivity, ?_⟩
  intro x q r hq hr hqr i
  have hdeg := hP.natDegree_map (MvPolynomial.eval x)
  calc
    ‖q.coeff i‖ ≤ (2 : ℝ) ^ (P.map (MvPolynomial.eval x)).natDegree *
        ((P.map (MvPolynomial.eval x)).sum fun _ z => ‖z‖) :=
      norm_coeff_le_of_monic_factor hq hr hqr i
    _ = (2 : ℝ) ^ P.natDegree * ∑ j ∈ S, ‖(P.coeff j).eval x‖ := by
      rw [Polynomial.sum_over_range _ (fun _ => norm_zero), hdeg]
      simp only [Polynomial.coeff_map, S]
    _ ≤ (2 : ℝ) ^ P.natDegree * ((∑ j ∈ S, A j) * max 1 ‖x‖ ^ d) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun j hj => (norm_mvPolynomial_eval_le (P.coeff j) x).trans <|
        mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (le_max_left _ _) (Finset.le_sup (f := fun j => (P.coeff j).totalDegree) hj))
          (hA j)
    _ = (2 : ℝ) ^ P.natDegree * (∑ j ∈ S, A j) * max 1 ‖x‖ ^ d := by
      rw [mul_assoc]

/-- An affine line has at most linear norm growth in its complex parameter. -/
theorem max_norm_complexAffineLine_le {ι : Type*} [Fintype ι] (a b : ι → ℂ) (z : ℂ) :
    max 1 ‖complexAffineLine a b z‖ ≤ (1 + ‖a‖ + ‖b - a‖) * max 1 ‖z‖ := by
  let B := max 1 ‖z‖
  have hB : 1 ≤ B := le_max_left _ _
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  apply max_le
  · exact one_le_mul_of_one_le_of_one_le
      ((le_add_of_nonneg_right (norm_nonneg a)).trans
        (le_add_of_nonneg_right (norm_nonneg (b - a)))) hB
  · change ‖a + z • (b - a)‖ ≤ _
    calc
      ‖a + z • (b - a)‖ ≤ ‖a‖ + ‖z‖ * ‖b - a‖ := by
        simpa only [norm_smul] using norm_add_le a (z • (b - a))
      _ ≤ ‖a‖ * B + B * ‖b - a‖ :=
        add_le_add (le_mul_of_one_le_right (norm_nonneg _) hB)
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
      _ ≤ (1 + ‖a‖ + ‖b - a‖) * B := by rw [add_mul, add_mul, one_mul, mul_comm ‖b - a‖ B]; linarith

end Langlands.Analysis
