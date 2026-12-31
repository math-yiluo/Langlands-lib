import Langlands.Endoscopy.SimultaneousTransfer.AlgebraicOrbit

/-! # Moving determinant of a two-factor exchange -/

noncomputable section
namespace Langlands.Endoscopy.TwistedTransferFactor

open SimultaneousTransfer Module
universe u

/-- In split coordinates the adjoint action exchanges the two Lie algebras.
The determinant on the quotient by the fixed space includes the contribution
of the anti-diagonal copy of the fixed space of the composite. -/
def ExchangeDeterminantStatement : Prop :=
  ∀ {F V W U : Type u} [Field F] [CharZero F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    (a : End F U) (e : U ≃ₗ[F] V × W) (f : W ≃ₗ[F] V) (g : V →ₗ[F] W),
    (∀ x, e (a x) = (f (e x).2, g (e x).1)) →
    let b := f.toLinearMap.comp g
    let r := finrank F (LinearMap.ker (LinearMap.id - b))
    finrank F (LinearMap.ker (LinearMap.id - a)) = r ∧
    movingDet a = 2 ^ r * movingDet b

end Langlands.Endoscopy.TwistedTransferFactor
