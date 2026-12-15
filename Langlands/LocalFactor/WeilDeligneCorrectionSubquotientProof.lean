import Langlands.LocalFactor.WeilDeligneCorrectionStatement
import Langlands.Weil.Representation.Semisimplification

/-! # Factorization on the inertia-fixed space of a Weil–Deligne pair -/

namespace Langlands.LocalFactor

universe uK uG uV

open WeilDeligne hiding eulerPolynomial

/-- Factor the Euler polynomial, its rational reciprocal and the determinant
of negative Frobenius along the fixed monodromy kernel and its quotient. -/
theorem wdCorrectionSubquotient : WDCorrectionSubquotientStatement.{uK, uG, uV} := by
  intro K _ G _ ν I _ Φ A
  have hconj : (kernelInInvariantsEquiv A I).conj
      ((inertiaOperator A I Φ).restrict (kernelInInvariants_stable A I Φ)) =
      kernelOperator A I Φ := rfl
  have hchar : (inertiaOperator A I Φ).charpoly =
      (kernelOperator A I Φ).charpoly * (quotientOperator A I Φ).charpoly := by
    rw [FiniteRepresentation.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ
      (kernelInInvariants A I) (inertiaOperator A I Φ) (kernelInInvariants_stable A I Φ),
      ← hconj, LinearEquiv.charpoly_conj]
    rfl
  have heuler : eulerPolynomial (inertiaOperator A I Φ) =
      eulerPolynomial (kernelOperator A I Φ) * eulerPolynomial (quotientOperator A I Φ) := by
    unfold eulerPolynomial
    rw [hchar, Polynomial.reverse_mul_of_domain]
  refine ⟨heuler, ?_, ?_⟩
  · unfold rationalLFactor rationalFactor
    rw [heuler, map_mul, mul_inv]
  · simpa only [Polynomial.eval_mul, LinearMap.eval_charpoly, map_zero, zero_sub,
      quotientDeterminant] using congrArg (Polynomial.eval (0 : K)) hchar

end Langlands.LocalFactor
