import Langlands.Endoscopy.Generic.SignedShift

/-! # A common power basis for signed regular centralizers -/

noncomputable section
namespace Langlands.Endoscopy.Generic

/-- Choose the degrees and scalars over the extension once, so that the
weighted powers form a basis over the base field at every full skew string. -/
def SignedPowersStatement : Prop :=
  ∀ {F E : Type} [Field F] [CharZero F] [Field E] [Algebra F E] [FiniteDimensional F E]
    (σ : E ≃ₐ[F] E) (_hσ : σ * σ = 1) (n : ℕ),
    let M := Matrix (Fin (n+1)) (Fin (n+1)) E
    let S := signedAdjoint σ (n+1)
    ∃ (m : ℕ) (u : Fin m → E) (k : Fin m → ℕ),
      let v := fun (X : M) j => u j • X ^ k j
      (∀ j, k j ≤ n ∧ u j ≠ 0) ∧
      (∀ X : M, S X = -X → ∀ j, S (v X j) = -v X j) ∧
      ∀ X : M, S X = -X → X ^ (n+1) = 0 → X ^ n ≠ 0 →
        LinearIndependent F (v X) ∧
        ∀ Y : M, S Y = -Y → (Commute Y X ↔ Y ∈ Submodule.span F (Set.range (v X)))

end Langlands.Endoscopy.Generic
