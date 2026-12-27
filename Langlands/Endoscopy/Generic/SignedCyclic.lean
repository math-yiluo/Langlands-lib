import Langlands.Endoscopy.Generic.SignedShift

/-! # Transport of a signed power basis to cyclic matrices -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open scoped Matrix

/-- A skew centralizer basis made of weighted powers of the shift gives a
skew centralizer basis with the same coefficients at every cyclic skew matrix. -/
def SignedCyclicStatement : Prop :=
  ∀ {F E : Type} [Field F] [CharZero F] [Field E] [Algebra F E] [FiniteDimensional F E]
    (σ : E ≃ₐ[F] E) (_hσ : σ * σ = 1) (n m : ℕ) (u : Fin m → E) (k : Fin m → ℕ),
    let M := Matrix (Fin (n+1)) (Fin (n+1)) E
    let S := signedAdjoint σ (n+1)
    let Z := oppositeUnitShift (n+1) E
    let v := fun (X : M) j => u j • X ^ k j
    let basisAt := fun X : M => LinearIndependent F (v X) ∧
      ∀ W : M, W ∈ Submodule.span F (Set.range (v X)) ↔ S W = -W ∧ Commute W X
    (∀ j, k j ≤ n) → basisAt Z →
    ∀ X : M, S X = -X → ∀ t : Fin (n+1) → E,
      LinearIndependent E (fun j : Fin (n+1) => X ^ j.val *ᵥ t) → basisAt X

end Langlands.Endoscopy.Generic
