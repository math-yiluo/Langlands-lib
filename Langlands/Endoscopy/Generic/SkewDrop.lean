import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-! # Strict centralizer bound below the orthogonal principal orbit -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Matrix Module

/-- If the nilpotency index is at most the defining dimension minus two,
the skew centralizer for a symmetric form has dimension strictly greater
than half the defining dimension. -/
def SkewDropStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Matrix ι ι F) (V : Submodule F (Matrix ι ι F)),
    IsUnit b → bᵀ = b → (∀ y, y ∈ V ↔ yᵀ * b + b * y = 0) →
    ∀ (x : V) (k : ℕ), k + 1 < Fintype.card ι → x.val ^ k = 0 →
    Fintype.card ι < 2 * finrank F (LinearMap.ker
      ((LinearMap.mulLeft F x.val - LinearMap.mulRight F x.val).comp V.subtype))

end Langlands.Endoscopy.Generic

