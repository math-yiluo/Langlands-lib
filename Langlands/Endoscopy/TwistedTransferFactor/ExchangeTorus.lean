import Langlands.Endoscopy.SimultaneousTransfer.AlgebraicOrbit

/-! # Moving torus directions for a two-factor exchange -/

noncomputable section
namespace Langlands.Endoscopy.TwistedTransferFactor
open SimultaneousTransfer Module
universe u

/-- A sign involution interchanges the positive and negative eigenspaces
on an invariant subspace containing all fixed directions. -/
def ExchangeTorusStatement : Prop :=
  ∀ {F V T : Type u} [Field F] [CharZero F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup T] [Module F T] [FiniteDimensional F T]
    (a s : End F V) (b : End F T) (i : T →ₗ[F] V),
    Function.Injective i → (∀ x, a (i x) = i (b x)) →
    LinearMap.ker (LinearMap.id - a) ≤ LinearMap.range i →
    (∀ x, s (i x) ∈ LinearMap.range i) → (∀ x, s (s x) = x) →
    (∀ x, a (s x) = -s (a x)) → (∀ x, b (b x) = x) →
    movingDet b = 2 ^ finrank F (LinearMap.ker (LinearMap.id - a))

end Langlands.Endoscopy.TwistedTransferFactor
