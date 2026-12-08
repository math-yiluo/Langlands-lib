import Mathlib.LinearAlgebra.Matrix.Diagonal
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Root coefficients for the matrix radial recursion -/

noncomputable section

set_option autoImplicit false

open Finset

namespace Langlands.Archimedean

variable {k K : Type*} [CommRing k] [Field K] [Algebra k K] {n : ℕ}
variable (a : Fin n → K)

/-- The off-diagonal matrix of the ordered root ratios on a diagonal torus. -/
def matrixRadialLaxRoot (i j : Fin n) : K := a i / (a i - a j)

/-- The symmetric coefficient obtained by differentiating an ordered root ratio. -/
def matrixRadialLaxCoupling (i j : Fin n) : K := a i * a j / (a i - a j) ^ 2

@[simp] theorem matrixRadialLaxRoot_self (i : Fin n) : matrixRadialLaxRoot a i i = 0 := by
  simp [matrixRadialLaxRoot]

@[simp] theorem matrixRadialLaxCoupling_self (i : Fin n) :
    matrixRadialLaxCoupling a i i = 0 := by
  simp [matrixRadialLaxCoupling]

theorem matrixRadialLaxCoupling_comm (i j : Fin n) :
    matrixRadialLaxCoupling a i j = matrixRadialLaxCoupling a j i := by
  rw [matrixRadialLaxCoupling, matrixRadialLaxCoupling, mul_comm, sub_sq_comm]

theorem matrixRadialLaxRoot_add_swap (ha : Function.Injective a) {i j : Fin n} (hij : i ≠ j) :
    matrixRadialLaxRoot a i j + matrixRadialLaxRoot a j i = 1 := by
  rw [matrixRadialLaxRoot, matrixRadialLaxRoot, show a j - a i = -(a i - a j) by ring,
    div_neg, ← sub_eq_add_neg, ← sub_div, div_self (sub_ne_zero.mpr (ha.ne hij))]

theorem matrixRadialLaxCoupling_eq (i j : Fin n) :
    matrixRadialLaxCoupling a i j =
      matrixRadialLaxRoot a i j ^ 2 - matrixRadialLaxRoot a i j := by
  by_cases h : a i = a j
  · simp [matrixRadialLaxCoupling, matrixRadialLaxRoot, h]
  · unfold matrixRadialLaxCoupling matrixRadialLaxRoot
    field_simp [sub_ne_zero.mpr h]
    ring

variable (D : Fin n → Derivation k K K)

theorem matrixRadialLaxRoot_deriv (ha : Function.Injective a)
    (hD : ∀ i j, D i (a j) = if j = i then a j else 0) (s i j : Fin n) :
    D s (matrixRadialLaxRoot a i j) =
      ((if j = s then 1 else 0) - (if i = s then 1 else 0)) * matrixRadialLaxCoupling a i j := by
  by_cases hij : i = j
  · subst j
    simp
  simp only [matrixRadialLaxRoot, matrixRadialLaxCoupling, (D s).leibniz_div, map_sub,
    hD, smul_eq_mul]
  split_ifs <;> field_simp [sub_ne_zero.mpr (ha.ne hij)] <;> ring

theorem matrixRadialLaxCoupling_deriv (ha : Function.Injective a)
    (hD : ∀ i j, D i (a j) = if j = i then a j else 0) (s i j : Fin n) :
    D s (matrixRadialLaxCoupling a i j) =
      ((if j = s then 1 else 0) - (if i = s then 1 else 0)) *
        (2 * matrixRadialLaxRoot a i j - 1) * matrixRadialLaxCoupling a i j := by
  rw [matrixRadialLaxCoupling_eq a i j, map_sub, pow_two, Derivation.leibniz,
    smul_eq_mul, matrixRadialLaxRoot_deriv a D ha hD]
  simp only [matrixRadialLaxCoupling_eq a i j, pow_two]
  ring

/-- The symmetric matrix formed from the coupling coefficients and their row sums. -/
def matrixRadialLaxAuxiliary : Matrix (Fin n) (Fin n) K :=
  Matrix.diagonal (fun i => ∑ l, matrixRadialLaxCoupling a i l) -
    Matrix.of (matrixRadialLaxCoupling a)

private theorem matrixRadialLaxAuxiliary_mul_sub (i j : Fin n) :
    ((Matrix.of (matrixRadialLaxRoot a)) * matrixRadialLaxAuxiliary a -
      matrixRadialLaxAuxiliary a * (Matrix.of (matrixRadialLaxRoot a))) i j =
        ∑ l, (matrixRadialLaxCoupling a i l *
          (matrixRadialLaxRoot a l j - matrixRadialLaxRoot a i j) +
          matrixRadialLaxCoupling a l j *
            (matrixRadialLaxRoot a i j - matrixRadialLaxRoot a i l)) := by
  simp only [matrixRadialLaxAuxiliary, mul_sub, sub_mul, Matrix.mul_diagonal,
    Matrix.diagonal_mul, Matrix.sub_apply, Matrix.of_apply]
  simp only [Matrix.mul_apply, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro l _
  rw [matrixRadialLaxCoupling_comm a j l]
  ring

private theorem matrixRadialLaxAuxiliary_offDiagonal (ha : Function.Injective a)
    (i j : Fin n) (hij : i ≠ j) :
    ((Matrix.of (matrixRadialLaxRoot a)) * matrixRadialLaxAuxiliary a -
      matrixRadialLaxAuxiliary a * (Matrix.of (matrixRadialLaxRoot a))) i j = 0 := by
  rw [matrixRadialLaxAuxiliary_mul_sub]
  have hterm (l : Fin n) :
      matrixRadialLaxCoupling a i l *
        (matrixRadialLaxRoot a l j - matrixRadialLaxRoot a i j) +
        matrixRadialLaxCoupling a l j *
          (matrixRadialLaxRoot a i j - matrixRadialLaxRoot a i l) =
      (if l = i then matrixRadialLaxCoupling a i j * matrixRadialLaxRoot a i j else 0) -
        (if l = j then matrixRadialLaxCoupling a i j * matrixRadialLaxRoot a i j else 0) := by
    by_cases hli : l = i
    · subst l
      simp [hij]
    by_cases hlj : l = j
    · subst l
      simp [hij.symm]
    simp only [ite_eq_right hli, ite_eq_right hlj, sub_self, matrixRadialLaxRoot,
      matrixRadialLaxCoupling]
    field_simp [sub_ne_zero.mpr (ha.ne hij), sub_ne_zero.mpr (ha.ne (Ne.symm hli)),
      sub_ne_zero.mpr (ha.ne hlj)]
    ring
  simp_rw [hterm]
  simp [sum_sub_distrib]

private theorem matrixRadialLaxAuxiliary_diagonal (ha : Function.Injective a)
    (hD : ∀ i j, D i (a j) = if j = i then a j else 0) (i : Fin n) :
    ((Matrix.of (matrixRadialLaxRoot a)) * matrixRadialLaxAuxiliary a -
      matrixRadialLaxAuxiliary a * (Matrix.of (matrixRadialLaxRoot a))) i i =
        D i (∑ l, matrixRadialLaxCoupling a i l) := by
  rw [matrixRadialLaxAuxiliary_mul_sub, map_sum]
  apply sum_congr rfl
  intro l _
  by_cases hli : l = i
  · subst l
    simp
  rw [matrixRadialLaxCoupling_deriv a D ha hD, ite_eq_right hli, ite_eq_left rfl,
    matrixRadialLaxCoupling_comm a l i, matrixRadialLaxRoot_self, sub_zero, zero_sub]
  have h := matrixRadialLaxRoot_add_swap a ha hli
  rw [eq_sub_of_add_eq h]
  ring

/-- The root matrix commutator with the auxiliary matrix is the diagonal
derivative of its row-sum coefficients. -/
def MatrixRadialLaxCoefficientStatement : Prop :=
  Function.Injective a →
    (∀ i j, D i (a j) = if j = i then a j else 0) →
    Matrix.of (matrixRadialLaxRoot a) * matrixRadialLaxAuxiliary a -
      matrixRadialLaxAuxiliary a * Matrix.of (matrixRadialLaxRoot a) =
      Matrix.diagonal (fun i => D i (∑ l, matrixRadialLaxCoupling a i l))

theorem matrixRadialLaxCoefficient : MatrixRadialLaxCoefficientStatement a D := by
  intro ha hD
  ext i j
  by_cases hij : i = j
  · subst j
    simpa only [Matrix.diagonal_apply_eq] using matrixRadialLaxAuxiliary_diagonal a D ha hD i
  · rw [Matrix.diagonal_apply_ne _ hij]
    exact matrixRadialLaxAuxiliary_offDiagonal a ha i j hij

end Langlands.Archimedean
