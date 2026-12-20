import Langlands.Endoscopy.EllipticSL2.Matrix
import Langlands.ClassFieldTheory.Local.HilbertSymbol
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-! # Local rational classes and their quadratic signs -/

noncomputable section

open scoped MatrixGroups
open Langlands.LocalClassField

namespace Langlands.Endoscopy.EllipticSL2

/-- Conjugation of the torus point by the matrix with diagonal entries `t, 1`. -/
def scaled {F : Type*} [Field F] {d : F} (z : Torus d) (t : Fˣ) : SL(2, F) :=
  ⟨!![z.val.val.re, (t : F) * z.val.val.im;
      (↑t⁻¹ : F) * (d * z.val.val.im), z.val.val.re], by
    have h := (embed d z).property
    rw [Matrix.det_fin_two] at h ⊢
    change z.val.val.re * z.val.val.re -
      ((t : F) * z.val.val.im) * ((↑t⁻¹ : F) * (d * z.val.val.im)) = 1
    rw [mul_mul_mul_comm (t : F), Units.mul_inv, one_mul]
    exact h⟩

open Classical in
/-- The quadratic sign of the upper-right entry relative to that of the base point.
The zero convention only matters outside the regular trace fibre. -/
def classSign {F : Type} [Field F] {d : F} [Fact (¬ IsSquare d)]
    (z : Torus d) (δ : SL(2, F)) : ℂ :=
  if h : δ.val 0 1 / z.val.val.im ≠ 0 then
    normSign (Extension d) (Units.mk0 _ h) else 0

/-- The norm quotient is the group of signs. In the regular trace fibre the sign
is visible in a matrix entry and distinguishes exactly the rational classes. -/
def LocalClasses {F : Type} [Field F] (d : F) [Fact (¬ IsSquare d)] : Prop :=
  let N := (Units.map (Algebra.norm F (S := Extension d))).range
  (∃ e : (Fˣ ⧸ N) ≃* ℤˣ, ∀ t : Fˣ,
    ((e (QuotientGroup.mk t) : ℤ) : ℂ) = normSign (Extension d) t) ∧
  ∀ z : Torus d, z.val.val.im ≠ 0 →
    let γ := embed d z
    let fibre := {δ : SL(2, F) // δ.val.trace = γ.val.trace}
    (∀ δ : fibre, δ.val.val 0 1 ≠ 0 ∧
      ∀ g : Matrix.GeneralLinearGroup (Fin 2) F,
        g * Matrix.SpecialLinearGroup.toGL γ * g⁻¹ = Matrix.SpecialLinearGroup.toGL δ.val →
        (δ.val.val 0 1 / z.val.val.im) * (Matrix.GeneralLinearGroup.det g : F) =
          g.val 0 0 ^ 2 - d * g.val 0 1 ^ 2 ∧
        classSign z δ.val = normSign (Extension d) (Matrix.GeneralLinearGroup.det g)) ∧
    (∀ δ δ' : fibre, classSign z δ.val = classSign z δ'.val ↔ IsConj δ.val δ'.val) ∧
    (∀ t : Fˣ, (scaled z t).val.trace = γ.val.trace ∧
      classSign z (scaled z t) = normSign (Extension d) t) ∧
    (∀ t : Fˣ, t ∉ N → ∀ δ : fibre, IsConj γ δ.val ↔ ¬ IsConj (scaled z t) δ.val) ∧
    classSign z γ⁻¹ = normSign (Extension d) (-1 : Fˣ)

/-- The nonarchimedean and real comparisons, including the two opposite real rotations. -/
def LocalStatement : Prop :=
  (∀ (F : Type) [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (d : F) [Fact (¬ IsSquare d)],
    LocalClasses d ∧ ∀ (hd : d ≠ 0) (t : Fˣ),
      normSign (Extension d) t = ((hilbertSymbol F (Units.mk0 d hd) t : ℤ) : ℂ)) ∧
  (∀ d : ℝ, ∀ [Fact (¬ IsSquare d)], LocalClasses d ∧
    ∀ t : ℝˣ, normSign (Extension d) t = if 0 < (t : ℝ) then 1 else -1) ∧
  (∃ z : Torus (-1 : ℝ), z.val.val.re = 0 ∧ z.val.val.im = 1 ∧
    ¬ IsConj (embed _ z) (embed _ z)⁻¹)

end Langlands.Endoscopy.EllipticSL2
