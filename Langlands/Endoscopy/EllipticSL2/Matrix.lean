import Mathlib.Algebra.QuadraticAlgebra.NormDeterminant
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.RingTheory.Norm.Defs
import Mathlib.Tactic.FinCases

/-! # The norm-one matrix embedding for SL₂ -/

noncomputable section

open scoped MatrixGroups QuadraticAlgebra

namespace Langlands.Endoscopy.EllipticSL2

universe u v

variable {R : Type u} [CommRing R] {d : R}

/-- Quadratic algebra in the coordinate η with η² = d. -/
abbrev Extension (d : R) := QuadraticAlgebra R d 0

/-- Norm-one points of the quadratic algebra over the coefficient ring. -/
abbrev Torus (d : R) := (Units.map (Algebra.norm R (S := Extension d))).ker

/-- The convention of Kaletha, Singapore lectures (2.2.1). -/
def matrix (d : R) : Extension d →ₐ[R] Matrix (Fin 2) (Fin 2) R where
  toFun z := !![z.re, z.im; d * z.im, z.re]
  map_zero' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_add' x y := by ext i j; fin_cases i <;> fin_cases j <;> simp [mul_add]
  map_mul' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  commutes' r := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Algebra.algebraMap_eq_smul_one]

theorem matrix_apply (z : Extension d) :
    matrix d z = !![z.re, z.im; d * z.im, z.re] := rfl

theorem matrix_injective (d : R) : Function.Injective (matrix d) := by
  intro x y h
  exact QuadraticAlgebra.ext (congrArg (fun M => M 0 0) h) (congrArg (fun M => M 0 1) h)

theorem norm_eq (z : Extension d) : Algebra.norm R z = z.norm :=
  QuadraticAlgebra.det_toLinearMap_eq_norm z

theorem det_matrix (z : Extension d) : (matrix d z).det = Algebra.norm R z := by
  rw [norm_eq, matrix_apply, Matrix.det_fin_two]
  simp [QuadraticAlgebra.norm_def]
  ring

/-- Inclusion of the norm-one group into the determinant-one matrices. -/
def embed (d : R) : Torus d →* SL(2, R) where
  toFun z := ⟨matrix d z.val.val, by
    rw [det_matrix]
    exact congrArg Units.val (MonoidHom.mem_ker.mp z.property)⟩
  map_one' := Subtype.ext (map_one (matrix d))
  map_mul' x y := Subtype.ext (map_mul (matrix d) x.val.val y.val.val)

theorem embed_val (z : Torus d) : (embed d z).val = matrix d z.val.val := rfl

theorem embed_injective (d : R) : Function.Injective (embed d) := by
  intro x y h
  exact Subtype.ext (Units.ext (matrix_injective d (congrArg Subtype.val h)))

variable {S : Type v} [CommRing S]

/-- Scalar extension in the coordinates of the quadratic algebra. -/
def mapExtension (f : R →+* S) (d : R) : Extension d →+* Extension (f d) where
  toFun z := ⟨f z.re, f z.im⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp

theorem norm_mapExtension (f : R →+* S) (z : Extension d) :
    Algebra.norm S (mapExtension f d z) = f (Algebra.norm R z) := by
  simp [norm_eq, QuadraticAlgebra.norm_def, mapExtension]

/-- Scalar extension on norm-one points. -/
def mapTorus (f : R →+* S) (d : R) : Torus d →* Torus (f d) where
  toFun z := ⟨Units.map (mapExtension f d).toMonoidHom z.val, by
    apply MonoidHom.mem_ker.mpr
    apply Units.ext
    change Algebra.norm S (mapExtension f d z.val.val) = 1
    rw [norm_mapExtension]
    have hz : Algebra.norm R z.val.val = 1 := congrArg Units.val (MonoidHom.mem_ker.mp z.property)
    rw [hz, map_one]⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' x y := Subtype.ext (map_mul _ x.val y.val)

theorem embed_map (f : R →+* S) (z : Torus d) :
    embed (f d) (mapTorus f d z) = Matrix.SpecialLinearGroup.map f (embed d z) := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  change matrix (f d) (mapExtension f d z.val.val) i j = f (matrix d z.val.val i j)
  fin_cases i <;> fin_cases j <;> simp [matrix_apply, mapExtension]

end Langlands.Endoscopy.EllipticSL2
