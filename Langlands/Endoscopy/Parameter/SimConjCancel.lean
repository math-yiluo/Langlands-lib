import Langlands.Endoscopy.Parameter.BlockConjugacy

/-! # Cancelling a common block under simultaneous conjugacy -/

noncomputable section
namespace Langlands.Endoscopy.Parameter
open Matrix

universe x v

/-- **Cancellation of a common summand (Krull–Schmidt).** If the block sums `A ⊕ Q` and
`B ⊕ Q` of two families of square complex matrices indexed by `X` are simultaneously
conjugate, then so are `A` and `B`. -/
def SimConjCancelStatement : Prop :=
  ∀ {X : Type x} {m n k : Type v} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [Fintype k] [DecidableEq k] (A : X → Matrix m m ℂ) (B : X → Matrix n n ℂ)
    (Q : X → Matrix k k ℂ),
    SimConj (fun t => Matrix.fromBlocks (A t) 0 0 (Q t))
        (fun t => Matrix.fromBlocks (B t) 0 0 (Q t)) →
      SimConj A B

end Langlands.Endoscopy.Parameter
