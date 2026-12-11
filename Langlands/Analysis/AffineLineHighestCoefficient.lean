import Langlands.Analysis.AffineLineCoefficientPolynomial
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-! # The highest coefficient of a polynomial on an affine line -/

set_option autoImplicit false

open Polynomial

namespace Langlands.Analysis

universe u

private theorem coeff_prod_sum_of_natDegree_le {ι : Type u}
    (s : Finset ι) (f : ι → ℂ[X]) (n : ι → ℕ)
    (h : ∀ i ∈ s, (f i).natDegree ≤ n i) :
    (∏ i ∈ s, f i).coeff (∑ i ∈ s, n i) = ∏ i ∈ s, (f i).coeff (n i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      have hs (j : ι) (hj : j ∈ s) : (f j).natDegree ≤ n j :=
        h j (Finset.mem_insert_of_mem hj)
      simp only [Finset.prod_insert hi, Finset.sum_insert hi]
      rw [coeff_mul_add_eq_of_natDegree_le (h i (Finset.mem_insert_self i s))
        ((natDegree_prod_le _ _).trans (Finset.sum_le_sum hs)), ih hs]

/-- Substituting affine linear polynomials bounds the degree by the original
total degree. At any degree bounding that total degree, the coefficient
is independent of the constant terms of the substitution. -/
def AffineLineHighestCoefficientStatement : Prop :=
  ∀ {ι : Type u} (p : MvPolynomial ι ℂ) (a b : ι → ℂ) (d : ℕ), p.totalDegree ≤ d →
    let f (z : ι → ℂ) := p.eval₂ C (fun i => C (z i) + C (b i) * Polynomial.X)
    (f a).natDegree ≤ d ∧ ∀ a' : ι → ℂ, (f a).coeff d = (f a').coeff d

theorem affineLineHighestCoefficient : AffineLineHighestCoefficientStatement.{u} := by
  classical
  intro ι p a b d hd f
  let l (z : ι → ℂ) (i : ι) := C (z i) + C (b i) * Polynomial.X
  have hl (z : ι → ℂ) (i : ι) : (l z i).natDegree ≤ 1 := by
    change (C (z i) + C (b i) * Polynomial.X).natDegree ≤ 1
    rw [natDegree_C_add]
    exact (natDegree_C_mul_le _ _).trans natDegree_X_le
  have hc (z : ι → ℂ) (i : ι) : (l z i).coeff 1 = b i := by
    simp [l]
  have hp (z : ι → ℂ) (m : ι →₀ ℕ) :
      (∏ i ∈ m.support, l z i ^ m i).natDegree ≤ m.degree := by
    refine (natDegree_prod_le _ _).trans ?_
    exact Finset.sum_le_sum fun i _ => by
      simpa only [mul_one] using natDegree_pow_le_of_le (m i) (hl z i)
  have hf (z : ι → ℂ) :
      f z = ∑ m ∈ p.support, C (p.coeff m) * ∏ i ∈ m.support, l z i ^ m i :=
    MvPolynomial.eval₂_eq _ _ _
  constructor
  · rw [hf]
    exact natDegree_sum_le_of_forall_le _ _ fun m hm =>
      (natDegree_C_mul_le _ _).trans ((hp a m).trans ((MvPolynomial.le_totalDegree hm).trans hd))
  · intro a'
    rw [hf a, hf a', finsetSum_coeff, finsetSum_coeff]
    refine Finset.sum_congr rfl fun m hm => ?_
    simp only [coeff_C_mul]
    have hm' : m.degree ≤ d := (MvPolynomial.le_totalDegree hm).trans hd
    rcases lt_or_eq_of_le hm' with hlt | heq
    · rw [coeff_eq_zero_of_natDegree_lt ((hp a m).trans_lt hlt),
        coeff_eq_zero_of_natDegree_lt ((hp a' m).trans_lt hlt)]
    · have htop (z : ι → ℂ) :
          (∏ i ∈ m.support, l z i ^ m i).coeff m.degree = ∏ i ∈ m.support, b i ^ m i := by
        change (∏ i ∈ m.support, l z i ^ m i).coeff (∑ i ∈ m.support, m i) =
          ∏ i ∈ m.support, b i ^ m i
        rw [coeff_prod_sum_of_natDegree_le _ _ _ (fun i _ => by
          simpa only [mul_one] using natDegree_pow_le_of_le (m i) (hl z i))]
        refine Finset.prod_congr rfl fun i _ => ?_
        simpa only [mul_one, hc] using coeff_pow_of_natDegree_le (m := m i) (hl z i)
      rw [← heq, htop a, htop a']

end Langlands.Analysis
