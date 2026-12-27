import Langlands.Endoscopy.Generic.SignedOrbitModulus
import Langlands.Endoscopy.Generic.SignedShift

/-! # Weighted power degrees in the signed Lie algebra -/

noncomputable section
namespace Langlands.Endoscopy.Generic

/-- The skew space has nondegenerate trace form and is closed under commutators.
A common power basis for its regular nilpotent centralizers has twice its total
power degree equal to the commutator rank at the shift. -/
def SignedDegreesStatement : Prop :=
  ∀ {F E : Type} [Field F] [CharZero F] [Field E] [Algebra F E] [FiniteDimensional F E]
    {T : Type} [AddCommGroup T] [Module F T] [FiniteDimensional F T]
    (σ : E ≃ₐ[F] E) (_hσ : σ * σ = 1) (n : ℕ)
    (i : T →ₗ[F] Matrix (Fin (n+1)) (Fin (n+1)) E) (z : T),
    Function.Injective i → (∀ v, v ∈ Set.range i ↔ signedAdjoint σ (n+1) v = -v) →
    i z = oppositeUnitShift (n+1) E →
    (∀ y, (∀ w, signedTraceForm F E (n+1) (i y) (i w) = 0) → y = 0) ∧
    (∀ y w, i y * i w - i w * i y ∈ i.range) ∧
    ∃ (m : ℕ) (u : Fin m → E) (k : Fin m → ℕ),
      let v := fun y j => u j • i y ^ k j
      signedOrbitDimension i z = ∑ j, 2 * k j ∧
      (∀ j, k j ≤ n ∧ u j ≠ 0) ∧ (∀ y j, v y j ∈ i.range) ∧
      ∀ y, i y ^ (n+1) = 0 → i y ^ n ≠ 0 →
        LinearIndependent F (v y) ∧
        ∀ w, Commute (i w) (i y) ↔ i w ∈ Submodule.span F (Set.range (v y))

end Langlands.Endoscopy.Generic
