import Langlands.Algebra.RootValuation.TwistedPolynomial
import Langlands.Algebra.AffineJet.PolynomialLifting

/-! # The Jacobian of a twisted Cartan polynomial map -/

set_option autoImplicit false
noncomputable section

namespace Langlands.RootValuation

open Module AffineJet
open scoped ENat

/-- The linear polynomial for a root differential in ordinary coordinates. -/
def formPolynomial {k V : Type*} [Field k] [AddCommGroup V] [Module k V] {n : ℕ}
    (B : Basis (Fin n) k V) (a : V →ₗ[k] k) : MvPolynomial (Fin n) k :=
  ∑ j, MvPolynomial.C (a (B j)) * MvPolynomial.X j

/-- Determinant chain rule over the ramified ring and the valuation contribution
of the twisted basis. This includes a zero determinant, of order infinity. -/
def TwistedChainRuleStatement : Prop :=
  ∀ (k V : Type*) [Field k] [AddCommGroup V] [Module k V]
    (w : V ≃ₗ[k] V) (ζ : k) (ℓ n : ℕ) (E : TwistedBasis w ζ ℓ n)
    (B : Basis (Fin n) k V) (f : Fin n → MvPolynomial (Fin n) k)
    (g : Fin n → MvPolynomial (Fin n) (PowerSeries k)), E.IsTwist B f g →
    ∀ x : Fin n → PowerSeries k,
      let J := MvPolynomial.eval₂ PowerSeries.C (seriesCoordinates B (E.expand x)) (jacobian f).det
      PowerSeries.expand ℓ E.period_pos.ne' (jacobianAt g x).det = J * (E.matrix B).det ∧
      ℓ • jacobianOrder g x = J.order + ↑(∑ i, (E.shift i).val)

/-- If the split determinant squared is the product of the forms up to a unit,
then twice the order of the twisted determinant, in the ramified parameter,
is the sum of their orders plus the scaled rank defect. -/
def TwistedJacobianStatement : Prop :=
  ∀ (k V I : Type*) [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [Fintype I] (α : I → V →ₗ[k] k) (w : V ≃ₗ[k] V) (ζ : k) (ℓ n : ℕ)
    (E : TwistedBasis w ζ ℓ n) (B : Basis (Fin n) k V) (M : Matrix (Fin n) (Fin n) ℤ),
    M ^ ℓ = 1 → LinearMap.toMatrix B B w.toLinearMap = M.map (Int.castRingHom k) →
    ∀ (f : Fin n → MvPolynomial (Fin n) k) (g : Fin n → MvPolynomial (Fin n) (PowerSeries k)),
    E.IsTwist B f g →
    (∃ c : kˣ, (jacobian f).det ^ 2 = MvPolynomial.C (c : k) * ∏ i, formPolynomial B (α i)) →
    ∀ (m : I → ℕ) (x : Fin n → PowerSeries k), E.expand x ∈ cartanStratum α w ζ m →
      (2 * ℓ) • jacobianOrder g x = ↑((∑ i, m i) + ℓ * conductor w)

end Langlands.RootValuation
