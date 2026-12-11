import Langlands.AbelianVariety.FiniteField.FrobeniusTatePowerPolynomial
import Langlands.Algebra.RightMultiplicationPolynomial
import Langlands.Shimura.Coefficients.AlgebraicPointWeilPolynomial

/-! # The Weil polynomial of a similitude in a rational Tate frame -/

noncomputable section

open AlgebraicGeometry Polynomial
open scoped TensorProduct

namespace Langlands.Shimura.AlgebraInvolution

open Langlands.AbelianScheme

variable {A : Type} [Ring A] [Algebra ℚ A] {σ : AlgebraInvolution ℚ A}
  {L : Type*} [CommRing L] [Algebra ℚ L]

/-- In the frame `e`, the `m`-th power of Tate Frobenius acts by right
multiplication by the underlying element of `a`. -/
def TateFrobeniusFrameAgreement
    {k : Type*} [Field k] [Finite k] (X : AbelianScheme (Spec (.of k)))
    (p : ℕ) [Fact p.Prime] (m : ℕ) (a : σ.Points L)
    (e : L ⊗[ℚ] A ≃ₗ[ℚ] Tate.PrimeAdic.Rational X (Scheme.specAlgebraicClosure k) p) : Prop :=
  ∀ x : L ⊗[ℚ] A, (rationalTateFrobenius X p ^ m) (e x) =
    e (x * (a.val.1 : L ⊗[ℚ] A))

set_option maxHeartbeats 1000000 in
/-- If right multiplication by a similitude is a positive power of scheme
Frobenius in a rational Tate frame, the similitude has that power's rational
Weil polynomial. -/
theorem hasWeilPointPolynomial_of_rightMultiplication_tateFrobenius
    {k : Type*} [Field k] [Finite k] (X : AbelianScheme (Spec (.of k)))
    (p : ℕ) [Fact p.Prime] (a : σ.Points L) {m : ℕ} (hm : 0 < m)
    (e : L ⊗[ℚ] A ≃ₗ[ℚ] Tate.PrimeAdic.Rational X (Scheme.specAlgebraicClosure k) p)
    (he : TateFrobeniusFrameAgreement X p m a e) :
    HasWeilPointPolynomial (Nat.card k ^ m) a := by
  let P := rationalTateFrobeniusPowWeilPolynomial X p hm
  obtain ⟨hmonic, hsep, hzero, hroots⟩ := P.property
  refine ⟨P.val, hmonic, hsep, ?_, hroots⟩
  simpa only [pow_one] using
    Langlands.Algebra.aeval_eq_zero_of_rightMultiplication_frame
      e (a.val.1 : L ⊗[ℚ] A) (rationalTateFrobenius X p ^ m) he 1
      (by simpa only [pow_one] using hzero)

end Langlands.Shimura.AlgebraInvolution
