import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.Transvection

/-! # Products of exponentials in complex general linear groups -/

noncomputable section

open NormedSpace
open scoped Classical Matrix.Norms.Operator

set_option autoImplicit false

namespace Langlands.Algebra

private theorem exp_of_sq_eq_zero {B : Type*} [Ring B] [TopologicalSpace B] [IsTopologicalRing B]
    [T2Space B] [Algebra ℚ B]
    {x : B} (hx : x * x = 0) : exp x = 1 + x := by
  rw [exp_eq_tsum_rat]
  change (∑' n : ℕ, (n.factorial : ℚ)⁻¹ • x ^ n) = 1 + x
  rw [tsum_eq_sum (s := Finset.range 2)]
  · norm_num [Finset.sum_range_succ]
  · intro j hj
    have h : 2 ≤ j := Nat.le_of_not_gt (fun h => hj (Finset.mem_range.mpr h))
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    simp [pow_add, pow_two, hx]

private theorem exp_single_eq_transvection {m : Type*} [Fintype m] [DecidableEq m]
    (t : Matrix.TransvectionStruct m ℂ) :
    exp (Matrix.single t.i t.j t.c) = t.toMatrix := by
  rw [Matrix.TransvectionStruct.toMatrix, Matrix.transvection, exp_of_sq_eq_zero]
  exact Matrix.single_mul_single_of_ne t.c t.i t.j t.i t.hij.symm t.c

/-- Every invertible complex matrix is a finite product of matrix exponentials. -/
theorem exists_list_exp_eq_matrix {m : Type*} [Fintype m] [DecidableEq m]
    (U : Matrix m m ℂ) (hU : IsUnit U) :
    ∃ L : List (Matrix m m ℂ), (L.map exp).prod = U := by
  obtain ⟨L, R, d, h⟩ := Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec U
  have hd : ∀ i, d i ≠ 0 := by
    have hdet := ((Matrix.isUnit_iff_isUnit_det U).mp hU).ne_zero
    rw [h] at hdet
    simp only [Matrix.det_mul, Matrix.TransvectionStruct.det_toMatrix_prod, one_mul, mul_one,
      Matrix.det_diagonal] at hdet
    exact fun i => Finset.prod_ne_zero_iff.mp hdet i (Finset.mem_univ i)
  let logEntry (t : Matrix.TransvectionStruct m ℂ) := Matrix.single t.i t.j t.c
  let logDiagonal := Matrix.diagonal (fun i => Complex.log (d i))
  have hdiag : exp logDiagonal = Matrix.diagonal d := by
    change exp (Matrix.diagonal (fun i => Complex.log (d i))) = _
    rw [Matrix.exp_diagonal]
    congr 1
    funext i
    calc
      exp (fun i => Complex.log (d i)) i = exp (Complex.log (d i)) :=
        map_exp (Pi.evalRingHom (fun _ : m => ℂ) i) (continuous_apply i) _
      _ = d i := by rw [← Complex.exp_eq_exp_ℂ, Complex.exp_log (hd i)]
  refine ⟨L.map logEntry ++ [logDiagonal] ++ R.map logEntry, ?_⟩
  simpa only [List.map_append, List.map_map, List.prod_append, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, Function.comp_def, logEntry, exp_single_eq_transvection,
    hdiag] using h.symm

/-- Every unit in a finite product of complex matrix algebras is a product of exponentials. -/
theorem exists_list_exp_eq_matrixProduct {ι m : Type*} [Fintype ι] [Fintype m] [DecidableEq m]
    (U : (ι → Matrix m m ℂ)ˣ) :
    ∃ L : List (ι → Matrix m m ℂ), (L.map exp).prod = (U : ι → Matrix m m ℂ) := by
  let f (s : Finset ι) (i : ι) : Matrix m m ℂ := if i ∈ s then U.val i else 1
  have hexp (i : ι) (X : ι → Matrix m m ℂ) : exp X i = exp (X i) :=
    map_exp (Pi.evalRingHom (fun _ : ι => Matrix m m ℂ) i)
      ((LinearMap.proj (R := ℂ) (φ := fun _ : ι => Matrix m m ℂ) i).continuous_of_finiteDimensional) X
  suffices ∀ s : Finset ι, ∃ L : List (ι → Matrix m m ℂ), (L.map exp).prod = f s by
    simpa [f] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨[], by ext i x y; simp [f]⟩
  | insert i s hi ih =>
    obtain ⟨L, hL⟩ := ih
    obtain ⟨J, hJ⟩ := exists_list_exp_eq_matrix (U.val i)
      (U.isUnit.map (Pi.evalMonoidHom (fun _ : ι => Matrix m m ℂ) i))
    let lift (X : Matrix m m ℂ) (j : ι) : Matrix m m ℂ := if j = i then X else 0
    refine ⟨J.map lift ++ L, ?_⟩
    rw [List.map_append, List.prod_append, hL]
    funext j
    change ((J.map lift).map exp).prod j * f s j = f (insert i s) j
    rw [show ((J.map lift).map exp).prod j =
        (((J.map lift).map exp).map (fun X => X j)).prod from
      map_list_prod (Pi.evalMonoidHom (fun _ : ι => Matrix m m ℂ) j) _]
    simp only [List.map_map, Function.comp_def, hexp]
    by_cases hj : j = i
    · subst j
      simp [lift, hJ, f, hi]
    · simp [lift, exp_zero, f, hj]

section Conjugation

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]

private local instance : NormedAlgebra ℚ B := NormedAlgebra.restrictScalars ℚ ℂ B

private def exponentialUnit [CompleteSpace B] (x : B) : Bˣ where
  val := exp x
  inv := exp (-x)
  val_inv := by rw [← exp_add_of_commute (Commute.refl x).neg_right, add_neg_cancel, exp_zero]
  inv_val := by rw [← exp_add_of_commute (Commute.refl x).neg_left, neg_add_cancel, exp_zero]

private def conjugationEnd : Bˣ →* Module.End ℂ B where
  toFun u := LinearMap.mulLeftRight ℂ (u.val, u.inv)
  map_one' := by
    ext y
    change 1 * y * 1 = y
    simp
  map_mul' u v := by
    ext y
    change (u.val * v.val) * y * (v.inv * u.inv) = u.val * (v.val * y * v.inv) * u.inv
    simp only [mul_assoc]

/-- In a finite basis, conjugation by a product of exponentials is the product of the
exponentials of the corresponding commutator operators. -/
theorem toMatrix_conjugation_eq_prod_exp {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b : Module.Basis κ ℂ B) (u : Bˣ) (L : List B)
    (hL : (L.map exp).prod = u.val) :
    LinearMap.toMatrix b b (LinearMap.mulLeftRight ℂ (u.val, u.inv)) =
      (L.map fun x => exp (LinearMap.toMatrix b b
        (LinearMap.mulLeft ℂ x - LinearMap.mulRight ℂ x))).prod := by
  have : FiniteDimensional ℂ B := b.finiteDimensional_of_finite
  have : CompleteSpace B := FiniteDimensional.complete ℂ B
  let T := LinearMap.toMatrixAlgEquiv b
  let left : B →ₐ[ℂ] Matrix κ κ ℂ := T.toAlgHom.comp (Algebra.lmul ℂ B)
  let right : Bᵐᵒᵖ →ₐ[ℂ] Matrix κ κ ℂ := T.toAlgHom.comp (Algebra.lsmul ℂ ℂ B)
  let conj : Bˣ →* Matrix κ κ ℂ := T.toMonoidHom.comp conjugationEnd
  have hunit : (L.map exponentialUnit).prod = u := by
    apply Units.ext
    change Units.coeHom B (L.map exponentialUnit).prod = u.val
    rw [map_list_prod, List.map_map]
    exact hL
  have hconj (x : B) : conj (exponentialUnit x) =
      exp (T (LinearMap.mulLeft ℂ x - LinearMap.mulRight ℂ x)) := by
    have hcomm : Commute (right (MulOpposite.op x)) (left x) := by
      change T (LinearMap.mulRight ℂ x) * T (LinearMap.mulLeft ℂ x) =
        T (LinearMap.mulLeft ℂ x) * T (LinearMap.mulRight ℂ x)
      rw [← map_mul, ← map_mul]
      congr 1
      ext y
      exact mul_assoc x y x
    have hsplit :
        T (LinearMap.mulLeft ℂ x - LinearMap.mulRight ℂ x) =
          -right (MulOpposite.op x) + left x := by
      rw [map_sub, sub_eq_neg_add]
      rfl
    have hright : right (MulOpposite.op (exp (-x))) = exp (-right (MulOpposite.op x)) := by
      rw [← exp_op, map_exp right right.toLinearMap.continuous_of_finiteDimensional,
        MulOpposite.op_neg, map_neg]
      rfl
    calc
      conj (exponentialUnit x) = right (MulOpposite.op (exp (-x))) * left (exp x) :=
        map_mul T _ _
      _ = exp (-right (MulOpposite.op x)) * exp (left x) := by
        rw [hright, map_exp left left.toLinearMap.continuous_of_finiteDimensional]
        rfl
      _ = exp (T (LinearMap.mulLeft ℂ x - LinearMap.mulRight ℂ x)) := by
        rw [hsplit]
        exact (exp_add_of_commute hcomm.neg_left).symm
  change conj u = _
  rw [← hunit, map_list_prod, List.map_map]
  simp only [Function.comp_def, hconj]
  rfl

end Conjugation

end Langlands.Algebra
