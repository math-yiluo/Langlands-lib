import Langlands.Algebra.RootValuation.TwistedBasis
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.RingTheory.PowerSeries.Expand

/-! # Descent of invariant polynomials to twisted Cartan coordinates -/

set_option autoImplicit false
noncomputable section

namespace Langlands.RootValuation

open Module AffineJet

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
  {w : V ≃ₗ[k] V} {ζ : k} {ℓ n : ℕ}

/-- Pullback by `w` fixes the polynomials, in coordinates given by `B`. -/
def InvariantInBasis (B : Basis (Fin n) k V) (w : V ≃ₗ[k] V)
    (f : Fin n → MvPolynomial (Fin n) k) : Prop :=
  ∀ i, MvPolynomial.bind₁ (fun j => ∑ a, MvPolynomial.C (B.repr (w (B a)) j) *
    MvPolynomial.X a) (f i) = f i

/-- Coordinates of a vector series in the parameter `u`. -/
def seriesCoordinates (B : Basis (Fin n) k V) (y : ℕ → V) : Fin n → PowerSeries k :=
  fun j => PowerSeries.mk fun r => B.repr (y r) j

/-- Matrix of the twisted basis in ordinary coordinates over the ramified ring. -/
def TwistedBasis.matrix (E : TwistedBasis w ζ ℓ n) (B : Basis (Fin n) k V) :
    Matrix (Fin n) (Fin n) (PowerSeries k) :=
  Matrix.of fun j a => PowerSeries.C (B.repr (E.basis a) j) * PowerSeries.X ^ (E.shift a).val

/-- After `t = u ^ ℓ`, `g` is the result of the twisted linear substitution into `f`. -/
def TwistedBasis.IsTwist (E : TwistedBasis w ζ ℓ n) (B : Basis (Fin n) k V)
    (f : Fin n → MvPolynomial (Fin n) k)
    (g : Fin n → MvPolynomial (Fin n) (PowerSeries k)) : Prop :=
  ∀ i, MvPolynomial.map (PowerSeries.expand ℓ E.period_pos.ne').toRingHom (g i) =
    MvPolynomial.eval₂ (MvPolynomial.C.comp PowerSeries.C)
      (fun j => ∑ a, MvPolynomial.C (E.matrix B j a) * MvPolynomial.X a) (f i)

/-- Descent as polynomials and compatibility with evaluation of power series. -/
def TwistedPolynomialStatement : Prop :=
  ∀ (k V : Type*) [Field k] [AddCommGroup V] [Module k V]
    (w : V ≃ₗ[k] V) (ζ : k) (ℓ n : ℕ) (E : TwistedBasis w ζ ℓ n)
    (B : Basis (Fin n) k V) (f : Fin n → MvPolynomial (Fin n) k),
    InvariantInBasis B w f →
    (∃! g, E.IsTwist B f g) ∧
    ∀ g, E.IsTwist B f g → ∀ (x : Fin n → PowerSeries k) (i : Fin n),
      PowerSeries.expand ℓ E.period_pos.ne' (evalArc g x i) =
        MvPolynomial.eval₂ PowerSeries.C (seriesCoordinates B (E.expand x)) (f i)

end Langlands.RootValuation
