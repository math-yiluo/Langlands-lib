import Langlands.Representation.Archimedean.MatrixRadialLaxCoefficients
import Mathlib.Tactic.LinearCombination

/-! # Commutation of normalized matrix radial trace operators -/

noncomputable section

set_option autoImplicit false

open Finset

namespace Langlands.Archimedean

variable {k K : Type*} [CommRing k] [Field K] [Algebra k K] {n : ℕ}
variable (a : Fin n → K) (D : Fin n → Derivation k K K)
variable (P : Fin n → Module.End k K)

/-- Quadratic operator built from commuting shifted Euler operators. -/
def matrixRadialLaxQuadratic : Module.End k K :=
  ∑ i, (P i ^ 2 - ((n : k) - 1) • P i)

private def diagonalOperators : Module.End k (Fin n → K) :=
  LinearMap.pi fun i => (P i).comp (LinearMap.proj i)

/-- The first-order recursion on the Vandermonde-normalized diagonal vector. -/
def matrixRadialLaxStep : Module.End k (Fin n → K) :=
  diagonalOperators P - (Matrix.of (matrixRadialLaxRoot a)).mulVecLin.restrictScalars k

theorem matrixRadialLaxStep_apply (F : Fin n → K) (i : Fin n) :
    matrixRadialLaxStep a P F i =
      P i (F i) - (Matrix.of (matrixRadialLaxRoot a)).mulVec F i := rfl

/-- The quadratic operator on the diagonal vector, with the symmetric matrix correction. -/
def matrixRadialLaxCorrectedQuadratic : Module.End k (Fin n → K) :=
  diagonalOperators (fun _ => matrixRadialLaxQuadratic P) -
    2 • (matrixRadialLaxAuxiliary a).mulVecLin.restrictScalars k

theorem matrixRadialLaxCorrectedQuadratic_apply (F : Fin n → K) (i : Fin n) :
    matrixRadialLaxCorrectedQuadratic a P F i =
      matrixRadialLaxQuadratic P (F i) - 2 * (matrixRadialLaxAuxiliary a).mulVec F i := by
  change matrixRadialLaxQuadratic P (F i) -
    (2 • (matrixRadialLaxAuxiliary a).mulVec F i : K) = _
  simp only [two_nsmul, two_mul]

private theorem quadratic_mul_sub
    (hP : ∀ i x f, P i (x * f) = D i x * f + x * P i f) (b f : K) :
    matrixRadialLaxQuadratic P (b * f) - b * matrixRadialLaxQuadratic P f =
      ∑ i, ((D i (D i b) - ((n : k) - 1) • D i b) * f +
        2 * D i b * P i f) := by
  simp only [matrixRadialLaxQuadratic, LinearMap.sum_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, pow_two, Module.End.mul_apply, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  simp only [hP, map_add, Algebra.smul_def]
  ring

private theorem root_deriv_sub
    (ha : Function.Injective a) (hD : ∀ i j, D i (a j) = if j = i then a j else 0)
    (s i j : Fin n) :
    D s (matrixRadialLaxRoot a i j) =
      (if j = s then matrixRadialLaxCoupling a i j else 0) -
        (if i = s then matrixRadialLaxCoupling a i j else 0) := by
  rw [matrixRadialLaxRoot_deriv a D ha hD]
  split_ifs <;> simp

private theorem coupling_deriv_swap
    (ha : Function.Injective a) (hD : ∀ i j, D i (a j) = if j = i then a j else 0)
    (i j : Fin n) :
    D j (matrixRadialLaxCoupling a i j) = -D i (matrixRadialLaxCoupling a i j) := by
  by_cases hij : i = j
  · subst j
    simp
  rw [matrixRadialLaxCoupling_deriv a D ha hD j i j,
    matrixRadialLaxCoupling_deriv a D ha hD i i j]
  simp [hij, Ne.symm hij]
  ring

private theorem quadratic_root_mul_sub
    (ha : Function.Injective a) (hD : ∀ i j, D i (a j) = if j = i then a j else 0)
    (hP : ∀ i x f, P i (x * f) = D i x * f + x * P i f)
    (i j : Fin n) (f : K) :
    matrixRadialLaxQuadratic P (matrixRadialLaxRoot a i j * f) -
        matrixRadialLaxRoot a i j * matrixRadialLaxQuadratic P f =
      -2 * D i (matrixRadialLaxCoupling a i j) * f +
        2 * matrixRadialLaxCoupling a i j * (P j f - P i f) := by
  let c := matrixRadialLaxCoupling a i j
  let g (s : Fin n) := (D s c - ((n : k) - 1) • c) * f + 2 * c * P s f
  rw [quadratic_mul_sub D P hP]
  calc
    _ = ∑ s, ((if j = s then g s else 0) - (if i = s then g s else 0)) := by
      apply sum_congr rfl
      intro s _
      simp only [root_deriv_sub a D ha hD, map_sub, apply_ite, map_zero, g, c]
      split_ifs <;> simp only [Algebra.smul_def] <;> ring
    _ = _ := by
      simp only [sum_sub_distrib, sum_ite_eq, mem_univ, ite_true, g, c,
        coupling_deriv_swap a D ha hD i j]
      ring

private theorem quadratic_commute (hc : ∀ i j, Commute (P i) (P j)) (i : Fin n) :
    Commute (matrixRadialLaxQuadratic P) (P i) := by
  unfold matrixRadialLaxQuadratic
  apply Commute.sum_left
  intro j _
  exact ((hc j i).pow_left 2).sub_left ((hc j i).smul_left _)

private theorem quadratic_step_sub
    (ha : Function.Injective a) (hD : ∀ i j, D i (a j) = if j = i then a j else 0)
    (hP : ∀ i x f, P i (x * f) = D i x * f + x * P i f)
    (hc : ∀ i j, Commute (P i) (P j)) (F : Fin n → K) (i : Fin n) :
    matrixRadialLaxQuadratic P (matrixRadialLaxStep a P F i) -
        matrixRadialLaxStep a P (fun j => matrixRadialLaxQuadratic P (F j)) i =
      2 * ∑ j, (D i (matrixRadialLaxCoupling a i j) * F j +
        matrixRadialLaxCoupling a i j * (P i (F j) - P j (F j))) := by
  have hcomm : matrixRadialLaxQuadratic P (P i (F i)) =
      P i (matrixRadialLaxQuadratic P (F i)) :=
    congrArg (fun T : Module.End k K => T (F i)) (quadratic_commute P hc i).eq
  calc
    _ = ∑ j, (matrixRadialLaxRoot a i j * matrixRadialLaxQuadratic P (F j) -
        matrixRadialLaxQuadratic P (matrixRadialLaxRoot a i j * F j)) := by
      simp only [matrixRadialLaxStep_apply, map_sub, Matrix.mulVec, dotProduct, Matrix.of_apply,
        map_sum, hcomm, sum_sub_distrib]
      ring
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      rw [← neg_sub, quadratic_root_mul_sub a D P ha hD hP]
      ring

private theorem auxiliary_step_sub
    (ha : Function.Injective a) (hD : ∀ i j, D i (a j) = if j = i then a j else 0)
    (hP : ∀ i x f, P i (x * f) = D i x * f + x * P i f)
    (F : Fin n → K) (i : Fin n) :
    (matrixRadialLaxAuxiliary a).mulVec (matrixRadialLaxStep a P F) i -
        matrixRadialLaxStep a P ((matrixRadialLaxAuxiliary a).mulVec F) i =
      ∑ j, (D i (matrixRadialLaxCoupling a i j) * F j +
        matrixRadialLaxCoupling a i j * (P i (F j) - P j (F j))) := by
  let B := Matrix.of (matrixRadialLaxRoot a)
  let H := matrixRadialLaxAuxiliary a
  let c := matrixRadialLaxCoupling a
  let s (j : Fin n) := ∑ l, c j l
  have hL (v : Fin n → K) : matrixRadialLaxStep a P v =
      (fun j => P j (v j)) - B.mulVec v := rfl
  have hH : H = Matrix.diagonal s - Matrix.of c := rfl
  have hBH : B * H - H * B = Matrix.diagonal (fun j => D j (s j)) :=
    matrixRadialLaxCoefficient a D ha hD
  have hsum : (∑ j, (D i (c i j) * F j + c i j * P i (F j))) -
      (∑ j, c i j * P j (F j)) =
      ∑ j, (D i (c i j) * F j + c i j * (P i (F j) - P j (F j))) := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    ring
  calc
    _ = H.mulVec (fun j => P j (F j)) i - P i (H.mulVec F i) +
        (B * H - H * B).mulVec F i := by
      simp only [hL, Matrix.mulVec_sub, Pi.sub_apply, Matrix.sub_mulVec,
        ← Matrix.mulVec_mulVec, H]
      ring
    _ = _ := by
      rw [hBH]
      simp only [hH, Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec_diagonal, map_sub]
      simp only [hP, Matrix.mulVec, dotProduct, Matrix.of_apply, map_sum]
      change _ = ∑ j, (D i (c i j) * F j + c i j * (P i (F j) - P j (F j)))
      rw [← hsum]
      ring

/-- The normalized trace recursion commutes with the corrected vector quadratic operator. -/
def MatrixRadialLaxCommutationStatement : Prop :=
  Function.Injective a →
    (∀ i j, D i (a j) = if j = i then a j else 0) →
    (∀ i x f, P i (x * f) = D i x * f + x * P i f) →
    (∀ i j, Commute (P i) (P j)) →
    Commute (matrixRadialLaxCorrectedQuadratic a P) (matrixRadialLaxStep a P)

theorem matrixRadialLaxCommutation : MatrixRadialLaxCommutationStatement a D P := by
  intro ha hD hP hc
  apply LinearMap.ext
  intro F
  funext i
  let L := matrixRadialLaxStep a P
  let Q := matrixRadialLaxQuadratic P
  let H := matrixRadialLaxAuxiliary a
  have hF : matrixRadialLaxCorrectedQuadratic a P F =
      (fun j => Q (F j)) - (fun j => 2 * H.mulVec F j) :=
    funext (matrixRadialLaxCorrectedQuadratic_apply a P F)
  have h2 : (fun j => 2 * H.mulVec F j) = H.mulVec F + H.mulVec F := by
    funext j
    simp only [two_mul, Pi.add_apply]
  change matrixRadialLaxCorrectedQuadratic a P (L F) i =
    L (matrixRadialLaxCorrectedQuadratic a P F) i
  rw [matrixRadialLaxCorrectedQuadratic_apply, hF, h2, map_sub, map_add]
  simp only [Pi.sub_apply, Pi.add_apply]
  have hq := quadratic_step_sub a D P ha hD hP hc F i
  have haux := auxiliary_step_sub a D P ha hD hP F i
  change Q (L F i) - L (fun j => Q (F j)) i = _ at hq
  change H.mulVec (L F) i - L (H.mulVec F) i = _ at haux
  change Q (L F i) - 2 * H.mulVec (L F) i =
    L (fun j => Q (F j)) i - (L (H.mulVec F) i + L (H.mulVec F) i)
  linear_combination hq - 2 * haux

private theorem auxiliary_constant (f : K) :
    (matrixRadialLaxAuxiliary a).mulVec (fun _ => f) = 0 := by
  funext i
  rw [matrixRadialLaxAuxiliary, Matrix.sub_mulVec]
  simp only [Pi.sub_apply, Matrix.mulVec_diagonal]
  change (∑ j, matrixRadialLaxCoupling a i j) * f -
    (∑ j, matrixRadialLaxCoupling a i j * f) = 0
  rw [← sum_mul, sub_self]

private theorem auxiliary_sum_mulVec (F : Fin n → K) :
    (∑ i, (matrixRadialLaxAuxiliary a).mulVec F i) = 0 := by
  have hcol (j : Fin n) : (∑ i, matrixRadialLaxAuxiliary a i j) = 0 := by
    simp only [matrixRadialLaxAuxiliary, Matrix.sub_apply, sum_sub_distrib,
      Matrix.diagonal_apply, Matrix.of_apply, sum_ite_eq', mem_univ, ite_true]
    rw [sub_eq_zero]
    exact sum_congr rfl fun i _ => matrixRadialLaxCoupling_comm a j i
  calc
    _ = ∑ j, (∑ i, matrixRadialLaxAuxiliary a i j) * F j := by
      simp only [Matrix.mulVec, dotProduct, sum_mul]
      exact sum_comm
    _ = 0 := by simp only [hcol, zero_mul, sum_const_zero]

/-- Sum of the normalized diagonal entries after `r` steps from a constant vector. -/
def matrixRadialLaxPowerSum (r : ℕ) (f : K) : K :=
  ∑ i, (matrixRadialLaxStep a P ^ r) (fun _ => f) i

/-- Each scalar trace operator commutes with the shifted quadratic operator. -/
theorem matrixRadialLaxPowerSum_commute
    (ha : Function.Injective a) (hD : ∀ i j, D i (a j) = if j = i then a j else 0)
    (hP : ∀ i x f, P i (x * f) = D i x * f + x * P i f)
    (hc : ∀ i j, Commute (P i) (P j)) (r : ℕ) (f : K) :
    matrixRadialLaxQuadratic P (matrixRadialLaxPowerSum a P r f) =
      matrixRadialLaxPowerSum a P r (matrixRadialLaxQuadratic P f) := by
  let F : Fin n → K := fun _ => f
  let L := matrixRadialLaxStep a P
  let Q := matrixRadialLaxQuadratic P
  let V := matrixRadialLaxCorrectedQuadratic a P
  have hconst : V F = fun _ => Q f := by
    funext j
    simp only [V, F, Q, matrixRadialLaxCorrectedQuadratic_apply, auxiliary_constant,
      Pi.zero_apply, mul_zero, sub_zero]
  have hcomm : V ((L ^ r) F) = (L ^ r) (V F) :=
    congrArg (fun T : Module.End k (Fin n → K) => T F)
      ((matrixRadialLaxCommutation a D P ha hD hP hc).pow_right r).eq
  have hsum (v : Fin n → K) : (∑ j, V v j) = Q (∑ j, v j) := by
    simp only [V, Q, matrixRadialLaxCorrectedQuadratic_apply, sum_sub_distrib, ← mul_sum,
      auxiliary_sum_mulVec, mul_zero, sub_zero, map_sum]
  change Q (∑ j, (L ^ r) F j) = ∑ j, (L ^ r) (fun _ => Q f) j
  rw [← hsum, hcomm, hconst]

end Langlands.Archimedean
