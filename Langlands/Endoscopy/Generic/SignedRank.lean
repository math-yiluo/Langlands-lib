import Langlands.Endoscopy.Generic.SignedOrbitModulus
import Langlands.Endoscopy.Generic.SignedShift

/-! # Maximal commutator rank at the opposite unit shift -/

namespace Langlands.Endoscopy.Generic

/-- The opposite shift has maximal orbit dimension on the full skew space
for the signed adjoint. -/
def SignedRankStatement : Prop :=
  ∀ {F E : Type} [NontriviallyNormedField F] [CharZero F] [CompleteSpace F]
    [NontriviallyNormedField E] [NormedAlgebra F E] [FiniteDimensional F E]
    {T : Type} [AddCommGroup T] [Module F T] [FiniteDimensional F T]
    (σ : E ≃ₐ[F] E) (_hσ : σ * σ = 1) (n : ℕ)
    (i : T →ₗ[F] Matrix (Fin (n+1)) (Fin (n+1)) E) (z : T),
    Function.Injective i → (∀ v, v ∈ Set.range i ↔ signedAdjoint σ (n+1) v = -v) →
    i z = oppositeUnitShift (n+1) E → ∀ y, signedOrbitDimension i y ≤ signedOrbitDimension i z

end Langlands.Endoscopy.Generic
