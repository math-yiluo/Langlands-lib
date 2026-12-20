import Langlands.Endoscopy.EllipticSL2.Matrix
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Trace

/-! # Stable and rational classes for the elliptic torus of SL₂ -/

noncomputable section

open scoped MatrixGroups

namespace Langlands.Endoscopy.EllipticSL2

universe u v

/-- The elliptic trace fibre is a single geometric class, and its rational classes
are labelled by the determinant of a GL₂ transporter modulo quadratic norms. -/
def ConjugacyStatement : Prop :=
  ∀ (F : Type u) [Field F] [CharZero F] (d : F) [Fact (¬ IsSquare d)]
    (z : Torus d), z.val.val.im ≠ 0 →
    let γ := embed d z
    let N := (Units.map (Algebra.norm F (S := Extension d))).range
    let fibre := {δ : SL(2, F) // δ.val.trace = γ.val.trace}
    (∀ (K : Type v) [Field K] [Algebra F K] [IsAlgClosed K] (δ : SL(2, F)),
      let i := Matrix.SpecialLinearGroup.map (n := Fin 2) (algebraMap F K)
      IsConj (i γ) (i δ) ↔ δ.val.trace = γ.val.trace) ∧
    (∀ δ : SL(2, F), δ.val.trace = γ.val.trace ↔
      ∃ g : Matrix.GeneralLinearGroup (Fin 2) F,
        g * Matrix.SpecialLinearGroup.toGL γ * g⁻¹ = Matrix.SpecialLinearGroup.toGL δ) ∧
    (∃ label : fibre → Fˣ ⧸ N, Function.Surjective label ∧
      (∀ δ : fibre, ∀ g : Matrix.GeneralLinearGroup (Fin 2) F,
        g * Matrix.SpecialLinearGroup.toGL γ * g⁻¹ = Matrix.SpecialLinearGroup.toGL δ.val →
          label δ = QuotientGroup.mk (Matrix.GeneralLinearGroup.det g)) ∧
      (∀ δ δ' : fibre, label δ = label δ' ↔ IsConj δ.val δ'.val)) ∧
    (IsConj γ γ⁻¹ ↔ (-1 : Fˣ) ∈ N)

end Langlands.Endoscopy.EllipticSL2
