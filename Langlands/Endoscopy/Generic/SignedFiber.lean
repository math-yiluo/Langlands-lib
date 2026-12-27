import Langlands.Endoscopy.Generic.SignedShift

/-! # Weighted power traces on the signed Lie algebra -/

noncomputable section
namespace Langlands.Endoscopy.Generic

/-- If weighted powers span the skew centralizer at the shift, their trace
coordinates distinguish exactly the fibers of the first ordinary power traces. -/
def SignedFiberStatement : Prop :=
  ∀ {F E : Type} [Field F] [CharZero F] [Field E] [Algebra F E] [FiniteDimensional F E]
    (σ : E ≃ₐ[F] E) (_hσ : σ * σ = 1) (n m : ℕ) (u : Fin m → E) (k : Fin m → ℕ),
    let M := Matrix (Fin (n+1)) (Fin (n+1)) E
    let S := signedAdjoint σ (n+1)
    let Z := oppositeUnitShift (n+1) E
    let χ := fun (X : M) j => Algebra.trace F E (Matrix.trace (u j • X ^ (k j + 1)))
    (∀ j, k j ≤ n) →
    (∀ W : M, S W = -W → Commute W Z →
      W ∈ Submodule.span F (Set.range (fun j => u j • Z ^ k j))) →
    ∀ X Y : M, S X = -X → S Y = -Y →
      (χ X = χ Y ↔ ∀ a : Fin (n+1), Matrix.trace (X ^ (a.val + 1)) =
        Matrix.trace (Y ^ (a.val + 1)))

end Langlands.Endoscopy.Generic
