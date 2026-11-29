import Langlands.Covering.BrylinskiDeligne.SymplecticSteinbergK2
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Matsumoto's factor formula on `SL₂`

For a field `F` and `g` in `SL(2, F)`, `sl2BruhatUnit g` is the unit `χ(g)` of
Matsumoto's Corollary 5.12: writing `g` as the matrix with rows `(s, t)` and `(u, v)`,
it is `u` when `u ≠ 0` and `v` when `u = 0`. For a Steinberg cocycle `c` on `Fˣ` with
values in a commutative group, `SteinbergCocycle.sl2Factor c g h` is the formula of
Corollary 5.12(a),
`c(χ(g), χ(h))⁻¹ c(χ(gh), -χ(g)⁻¹ χ(h))`.

This file defines both functions over an arbitrary field, proves the two evaluation
formulas of `sl2BruhatUnit` and proves that `sl2Factor` takes the value `1` at the
identity pair. It does not prove that `sl2Factor` is a two-cocycle on `SL(2, F)`.

Source: H. Matsumoto, *Sur les sous-groupes arithmétiques des groupes semi-simples
déployés* (1969), Corollary 5.12, printed p. 31 (PDF p. 32); source ID
`matsumoto-1969-sous-groupes-arithmetiques`, SHA-256
`4ac51e1290e2ab3c633d5a55378eb078f88d824bb3d28aac3585fce0595db5ca`.
-/

open scoped MatrixGroups

namespace Langlands.Covering.BrylinskiDeligne

universe u v

variable {F : Type u} [Field F]

/-- If the lower-left entry of `g ∈ SL(2, F)` vanishes, the lower-right entry does not:
the determinant is then the product of the diagonal entries. -/
theorem sl2_lowerRight_ne_zero (g : SL(2, F)) (h : g 1 0 = 0) : g 1 1 ≠ 0 := by
  have hdet := g.det_coe
  rw [Matrix.det_fin_two, h, mul_zero, sub_zero] at hdet
  exact right_ne_zero_of_mul_eq_one hdet

open scoped Classical in
/-- Matsumoto's unit `χ(g)` on `SL(2, F)`: the lower-left entry of `g` on the large
Bruhat cell, where that entry is nonzero, and the lower-right entry on the upper
triangular cell, where the lower-left entry vanishes. -/
noncomputable def sl2BruhatUnit (g : SL(2, F)) : Fˣ :=
  if h : g 1 0 = 0 then Units.mk0 (g 1 1) (sl2_lowerRight_ne_zero g h)
  else Units.mk0 (g 1 0) h

/-- On the upper triangular cell, `sl2BruhatUnit g` is the lower-right entry. -/
theorem sl2BruhatUnit_of_eq_zero (g : SL(2, F)) (h : g 1 0 = 0) :
    sl2BruhatUnit g = Units.mk0 (g 1 1) (sl2_lowerRight_ne_zero g h) := by
  simp only [sl2BruhatUnit, h, ↓reduceDIte]

/-- On the large Bruhat cell, `sl2BruhatUnit g` is the lower-left entry. -/
theorem sl2BruhatUnit_of_ne_zero (g : SL(2, F)) (h : g 1 0 ≠ 0) :
    sl2BruhatUnit g = Units.mk0 (g 1 0) h := by
  simp only [sl2BruhatUnit, h, ↓reduceDIte]

/-- The field value of `sl2BruhatUnit g` on the upper triangular cell. -/
theorem coe_sl2BruhatUnit_of_eq_zero (g : SL(2, F)) (h : g 1 0 = 0) :
    (sl2BruhatUnit g : F) = g 1 1 := by
  rw [sl2BruhatUnit_of_eq_zero g h, Units.val_mk0]

/-- The field value of `sl2BruhatUnit g` on the large Bruhat cell. -/
theorem coe_sl2BruhatUnit_of_ne_zero (g : SL(2, F)) (h : g 1 0 ≠ 0) :
    (sl2BruhatUnit g : F) = g 1 0 := by
  rw [sl2BruhatUnit_of_ne_zero g h, Units.val_mk0]

/-- The identity matrix lies in the upper triangular cell with lower-right entry `1`. -/
@[simp] theorem sl2BruhatUnit_one : sl2BruhatUnit (1 : SL(2, F)) = 1 := by
  have h10 : (1 : SL(2, F)) 1 0 = 0 := by
    change (1 : Matrix (Fin 2) (Fin 2) F) 1 0 = 0
    exact Matrix.one_apply_ne (by decide)
  have h11 : (1 : SL(2, F)) 1 1 = 1 := by
    change (1 : Matrix (Fin 2) (Fin 2) F) 1 1 = 1
    exact Matrix.one_apply_eq 1
  apply Units.ext
  rw [coe_sl2BruhatUnit_of_eq_zero 1 h10, h11, Units.val_one]

namespace SteinbergCocycle

variable {A : Type v} [CommGroup A]

/-- The formula of Matsumoto's Corollary 5.12(a):
`c(χ(g), χ(h))⁻¹ c(χ(gh), -χ(g)⁻¹ χ(h))`, where `χ` is `sl2BruhatUnit`. -/
noncomputable def sl2Factor (c : SteinbergCocycle F A) (g h : SL(2, F)) : A :=
  (c (sl2BruhatUnit g) (sl2BruhatUnit h))⁻¹ *
    c (sl2BruhatUnit (g * h)) (-((sl2BruhatUnit g)⁻¹ * sl2BruhatUnit h))

/-- The defining formula of `sl2Factor`. -/
theorem sl2Factor_apply (c : SteinbergCocycle F A) (g h : SL(2, F)) :
    c.sl2Factor g h = (c (sl2BruhatUnit g) (sl2BruhatUnit h))⁻¹ *
      c (sl2BruhatUnit (g * h)) (-((sl2BruhatUnit g)⁻¹ * sl2BruhatUnit h)) :=
  rfl

/-- At the identity pair both values of the cocycle have first argument `1`. -/
@[simp] theorem sl2Factor_one_one (c : SteinbergCocycle F A) :
    c.sl2Factor 1 1 = 1 := by
  simp only [sl2Factor_apply, mul_one, sl2BruhatUnit_one, one_left, inv_one]

end SteinbergCocycle

end Langlands.Covering.BrylinskiDeligne
