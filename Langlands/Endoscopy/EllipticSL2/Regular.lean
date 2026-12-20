import Langlands.Endoscopy.EllipticSL2.Matrix
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-! # Centralizers and eigenvalues of the norm-one matrices -/

noncomputable section

open scoped MatrixGroups

namespace Langlands.Endoscopy.EllipticSL2

universe u

/-- The full commutants over test rings, and the distinct nonsplit eigenvalues in the
elliptic field case. The conjugator has determinant one and works on the whole torus. -/
def RegularStatement : Prop :=
  (∀ (R : Type u) [CommRing R] (d : R) (z : Torus d), IsUnit z.val.val.im →
    (∀ M : Matrix (Fin 2) (Fin 2) R, Commute M (embed d z).val ↔
      ∃! w : Extension d, matrix d w = M) ∧
    (∀ g : Matrix.GeneralLinearGroup (Fin 2) R,
      Commute g (Matrix.SpecialLinearGroup.toGL (embed d z)) ↔
        ∃! w : (Extension d)ˣ, matrix d w.val = g.val) ∧
    (∀ g : SL(2, R), Commute g (embed d z) ↔ ∃! w : Torus d, embed d w = g)) ∧
  (∀ (F : Type u) [Field F] [CharZero F] (d : F) [Fact (¬ IsSquare d)],
    (∃ g : SL(2, Extension d), ∀ z : Torus d,
      (g⁻¹ * Matrix.SpecialLinearGroup.map (algebraMap F (Extension d)) (embed d z) * g).val =
        !![z.val.val, 0; 0, z.val.inv]) ∧
    ∀ z : Torus d, (z.val.val.im ≠ 0 ↔ z.val.val ≠ z.val.inv) ∧
      (z.val.val.im ≠ 0 → ∀ a : F, ((embed d z).val - a • (1 : Matrix (Fin 2) (Fin 2) F)).det ≠ 0))

end Langlands.Endoscopy.EllipticSL2
