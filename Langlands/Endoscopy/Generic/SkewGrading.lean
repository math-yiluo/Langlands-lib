import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # An integral grading for skew nilpotents -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Matrix Module

/-- A grading compatible with the form and the raising operator, with a
skew preimage of every positive homogeneous skew endomorphism. -/
def SkewGradingStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] {ι : Type} [Fintype ι] [DecidableEq ι]
    (b x : Matrix ι ι F), IsUnit b → (bᵀ = b ∨ bᵀ = -b) →
    IsNilpotent x → xᵀ * b + b * x = 0 →
    ∃ h : Matrix ι ι F, hᵀ * b + b * h = 0 ∧ h * x - x * h = (2 : F) • x ∧
    let W := fun j : ℤ => Module.End.eigenspace h.mulVecLin (j : F)
    (⨆ j, W j) = ⊤ ∧ iSupIndep W ∧
    (∀ i : ℤ, ∀ u ∈ W i, x *ᵥ u ∈ W (i + 2)) ∧
    (∀ i j : ℤ, i + j ≠ 0 → ∀ u ∈ W i, ∀ v ∈ W j, u ⬝ᵥ b *ᵥ v = 0) ∧
    ∀ j : ℤ, 0 < j → ∀ z : Matrix ι ι F,
      zᵀ * b + b * z = 0 → h * z - z * h = (j : F) • z →
      ∃ y : Matrix ι ι F, yᵀ * b + b * y = 0 ∧
        h * y - y * h = ((j - 2 : ℤ) : F) • y ∧ x * y - y * x = z

end Langlands.Endoscopy.Generic
