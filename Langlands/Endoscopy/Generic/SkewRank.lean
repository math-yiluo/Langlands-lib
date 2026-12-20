import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-! # Centralizers of noncyclic skew nilpotents -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Matrix Module

/-- A noncyclic nilpotent skew for a nondegenerate form has centralizer
of at least half the defining dimension, strictly more in symplectic type. -/
def SkewRankStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Matrix ι ι F) (V : Submodule F (Matrix ι ι F)),
    IsUnit b → (bᵀ = b ∨ bᵀ = -b) → (∀ y, y ∈ V ↔ yᵀ * b + b * y = 0) →
    ∀ x : V, IsNilpotent x.val → 1 < finrank F (LinearMap.ker x.val.mulVecLin) →
    let c := finrank F (LinearMap.ker
      ((LinearMap.mulLeft F x.val - LinearMap.mulRight F x.val).comp V.subtype))
    Fintype.card ι ≤ 2 * c ∧ (bᵀ = -b → Fintype.card ι < 2 * c)

end Langlands.Endoscopy.Generic
