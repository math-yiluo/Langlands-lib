import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Roots

/-! # Detecting the zero Laurent polynomial by evaluation at units -/

namespace Langlands.GroupScheme.GeneralLinear

variable {k : Type*} [Field k] [Infinite k]

/-- Vanishing at all units detects a Laurent polynomial over an infinite field. -/
theorem laurent_eq_zero_of_eval_units
    (p : LaurentPolynomial k)
    (hp : ∀ t : kˣ, LaurentPolynomial.eval₂ (RingHom.id k) t p = 0) :
    p = 0 := by
  obtain ⟨d, q, hq⟩ := LaurentPolynomial.exists_T_pow p
  have hq0 : q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.finite_singleton (0 : k)).infinite_compl.mono
    intro x hx
    have hx0 : x ≠ 0 := by simpa using hx
    have h := congrArg
      (LaurentPolynomial.eval₂ (RingHom.id k) (Units.mk0 x hx0)) hq
    rw [LaurentPolynomial.eval₂_toLaurent, map_mul, hp, zero_mul] at h
    simpa [Polynomial.IsRoot] using h
  have h : p * LaurentPolynomial.T (d : ℤ) = 0 := by
    rw [← hq, hq0, map_zero]
  have h' := congrArg (fun z => z * LaurentPolynomial.T (-(d : ℤ))) h
  simpa only [LaurentPolynomial.mul_T_assoc, add_neg_cancel,
    LaurentPolynomial.T_zero, mul_one, zero_mul] using h'

end Langlands.GroupScheme.GeneralLinear
