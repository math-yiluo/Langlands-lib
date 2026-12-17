import Langlands.Endoscopy.Parameter.ParityUniqueness

/-! # Invariant Gram matrices of an irreducible parameter

Mok §2.2, (2.2.3)–(2.2.6), and Arthur §1.2. A twisted centralizer element of an
irreducible conjugate-self-dual parameter is recorded by the invertible Gram matrix
of a conjugate-invariant pairing. Every such matrix has the unique parity of the
parameter, so the twisted endoscopic datum it determines is the simple one.
-/

noncomputable section
namespace Langlands.Endoscopy.Parameter

open Matrix

universe u

/-- For an irreducible representation, every invertible Gram matrix `A` satisfying the
invariance equation of `HasMatrixParity` also satisfies its parity equation
`Aᵀ = ε • (A * ρ d)`. Here `ε` is a parity of the representation, and the
representation has no other parity. -/
def InvariantGramParityStatement : Prop :=
  ∀ (Γ : Type u) [Group Γ] (D : ConjugationData Γ) (N : ℕ) (ρ : Γ →* GL (Fin N) ℂ),
    (matrixObject ρ).IsIrreducible →
    ∀ A : GL (Fin N) ℂ, (∀ g, ((ρ (D.c g)).val)ᵀ * A.val * (ρ g).val = A.val) →
    ∃ ε : ℂ, HasParity D ρ ε ∧ (A.val)ᵀ = ε • (A.val * (ρ D.d).val) ∧
      ∀ δ, HasParity D ρ δ → δ = ε

end Langlands.Endoscopy.Parameter
