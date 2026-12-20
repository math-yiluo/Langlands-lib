import Langlands.Endoscopy.EllipticSL2.Conjugacy
import Langlands.Stabilization.Elliptic.AdelicFibre

/-! # The elliptic trace fibre of SL₂ over the full adele ring -/

noncomputable section

open scoped MatrixGroups
open Langlands.Endoscopy.EllipticSL2 Langlands.Global

namespace Langlands.Stabilization.Elliptic.SL2

set_option autoImplicit false

universe u

/-- Transport by a general linear matrix, with its determinant used in the norm quotient. -/
def Transports {R : Type u} [CommRing R] (x y : SL(2, R))
    (g : Matrix.GeneralLinearGroup (Fin 2) R) : Prop :=
  g * Matrix.SpecialLinearGroup.toGL x * g⁻¹ = Matrix.SpecialLinearGroup.toGL y

/-- Determinant labels for the whole trace fibre, before taking any quotient by
principal idèles. The equalities include all transporters of every representative. -/
def AdelicTraceStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] (d : F) [Fact (¬ IsSquare d)]
    (z : Torus d), z.val.val.im ≠ 0 →
    let γ := Matrix.SpecialLinearGroup.map (diagonal F) (embed d z)
    let ι := Matrix.SpecialLinearGroup.map (n := Fin 2)
      (algebraMap (Adeles F) (GeometricAdeles F))
    let N := (Units.map (Algebra.norm (Adeles F) (S := Extension (diagonal F d)))).range
    let fibre := {δ : SL(2, Adeles F) // δ.val.trace = γ.val.trace}
    (∀ δ : SL(2, Adeles F), IsConj (ι γ) (ι δ) ↔ δ.val.trace = γ.val.trace) ∧
    (∀ δ : SL(2, Adeles F), δ.val.trace = γ.val.trace ↔ ∃ g, Transports γ δ g) ∧
    ∃ label : fibre → (Adeles F)ˣ ⧸ N, Function.Surjective label ∧
      (∀ δ : fibre, ∀ g, Transports γ δ.val g →
        label δ = QuotientGroup.mk (Matrix.GeneralLinearGroup.det g)) ∧
      (∀ δ δ' : fibre, label δ = label δ' ↔ IsConj δ.val δ'.val)

end Langlands.Stabilization.Elliptic.SL2
