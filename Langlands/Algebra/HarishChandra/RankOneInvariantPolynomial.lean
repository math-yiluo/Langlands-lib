import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Expand

/-!
# Even polynomials for rank-one restriction
-/

namespace Langlands.Algebra.HarishChandra

open Polynomial

variable {A : Type*} [CommRing A] [IsDomain A] [CharZero A]

/-- Invariance under negation of the variable gives a polynomial in its square. -/
theorem expand_two_contract_of_comp_neg_X {q : A[X]} (hq : q.comp (-X) = q) :
    expand A 2 (contract 2 q) = q := by
  ext n
  rw [coeff_expand (by decide : 0 < 2), coeff_contract (by decide : 2 ≠ 0)]
  split_ifs with hn
  · rw [Nat.div_mul_cancel hn]
  · have hodd : Odd n := Nat.not_even_iff_odd.mp (mt even_iff_two_dvd.mp hn)
    have hc := congrArg (fun p : A[X] => p.coeff n) hq
    change (q.comp (-X)).coeff n = q.coeff n at hc
    have he : (C (-1) * X : A[X]) = -X := by simp
    rw [← he, comp_C_mul_X_coeff, hodd.neg_one_pow, mul_neg_one] at hc
    have hz : (2 : A) * q.coeff n = 0 := by
      rw [two_mul, add_eq_zero_iff_eq_neg]
      exact hc.symm
    exact ((mul_eq_zero.mp hz).resolve_left two_ne_zero).symm

end Langlands.Algebra.HarishChandra
