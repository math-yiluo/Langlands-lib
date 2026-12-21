import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # The positive part of a skew grading lies in a commutator image -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Matrix Module

/-- Extend a lifting criterion for positive homogeneous skew matrices to
the positive filtration, described by vanishing of matrix coefficients
against complementary pairs of weight spaces. -/
def SkewImageStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] {ι : Type} [Fintype ι] [DecidableEq ι]
    (b x h : Matrix ι ι F), IsUnit b → hᵀ * b + b * h = 0 →
    let W := fun i : ℤ => Module.End.eigenspace h.mulVecLin (i : F)
    (⨆ i, W i) = ⊤ →
    (∀ d : ℤ, 0 < d → ∀ z : Matrix ι ι F,
      zᵀ * b + b * z = 0 → h * z - z * h = (d : F) • z →
      ∃ y : Matrix ι ι F, yᵀ * b + b * y = 0 ∧ x * y - y * x = z) →
    ∀ z : Matrix ι ι F, zᵀ * b + b * z = 0 →
      (∀ i j : ℤ, 0 ≤ i + j → ∀ u ∈ W i, ∀ v ∈ W j, u ⬝ᵥ b *ᵥ (z *ᵥ v) = 0) →
      ∃ y : Matrix ι ι F, yᵀ * b + b * y = 0 ∧ x * y - y * x = z

end Langlands.Endoscopy.Tempered
