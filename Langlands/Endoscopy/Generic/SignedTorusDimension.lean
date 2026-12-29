import Langlands.Endoscopy.Generic.SignedSplitting

/-! # The moving part of the signed torus -/

noncomputable section
namespace Langlands.Endoscopy.Generic

/-- The dimension left after subtracting the skew centralizer of the shift
from the full torus equals the excess of lower over upper moving directions. -/
def SignedTorusDimensionStatement : Prop :=
  ∀ {F E : Type} [Field F] [CharZero F] [Field E] [Algebra F E] [FiniteDimensional F E]
    {T : Type} [AddCommGroup T] [Module F T] [FiniteDimensional F T]
    (σ : E ≃ₐ[F] E) (_hσ : σ * σ = 1) (n : ℕ)
    (i : T →ₗ[F] Matrix (Fin (n+1)) (Fin (n+1)) E) (d : T → Module.End F T) (z : T),
    Function.Injective i → (∀ v, v ∈ Set.range i ↔ signedAdjoint σ (n+1) v = -v) →
    (∀ x u, i (d x u) = i x * i u - i u * i x) → i z = oppositeUnitShift (n+1) E →
    let X := signedMovingUpper σ (n+1)
    let Y := signedMovingLower σ (n+1)
    (n+1) * Module.finrank F E = Module.finrank F (d z).ker +
      (Module.finrank F Y - Module.finrank F X)

end Langlands.Endoscopy.Generic
