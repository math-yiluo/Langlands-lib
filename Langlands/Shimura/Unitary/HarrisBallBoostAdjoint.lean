import Langlands.Shimura.Unitary.HarrisBallCartan
import Langlands.Shimura.Unitary.HarrisUnitaryLieRealForm

/-! # The adjoint action of a Harris boost in Witt coordinates -/

noncomputable section

open NormedSpace Matrix
open scoped Matrix.Norms.Operator

set_option autoImplicit false

namespace Langlands.Shimura

open Langlands.Algebra.RankOneMatrix

attribute [local instance 100] LieRing.ofAssociativeRing

variable {r : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}

local notation "a" => (0 : Fin (r + 2))
local notation "b" => Fin.last (r + 1)
local notation "Mat" => Matrix (Fin (r + 2)) (Fin (r + 2)) ℂ
local notation "v" => harrisUnitaryMatrix (n := r + 2) (I := I) (d := d)
local notation "boost" => harrisBallBoost I d r
local notation "witt" => wittConjugation (harrisWitt_indices_ne r)

/-- In Witt coordinates, the diagonal entries are `exp t` at the first index, `exp (-t)` at the
last, and `1` at every remaining index. -/
def harrisBallWittDiagonal (r : ℕ) (t : ℝ) : Matrix (Fin (r + 2)) (Fin (r + 2)) ℂ :=
  diagonal (fun i => (Real.exp (t * (weight (0 : Fin (r + 2)) (Fin.last (r + 1)) i : ℝ)) : ℂ))

theorem harrisBallBoost_neg (t : ℝ) : boost (-t) = (boost t)⁻¹ := by
  refine mul_left_cancel (?_ : boost t * boost (-t) = boost t * (boost t)⁻¹)
  rw [← harrisBallBoost_add, add_neg_cancel, harrisBallBoost_zero, mul_inv_cancel]

set_option maxHeartbeats 800000 in
theorem harrisBallBoost_matrix_witt (t : ℝ) :
    (witt).symm (v (boost t) d) = harrisBallWittDiagonal r t := by
  let : CompleteSpace Mat := FiniteDimensional.complete ℂ Mat
  rw [harrisBallBoost, harrisUnitaryMatrix_exp]
  change (witt).symm (exp (t • ((harrisBallSplitGenerator I d r : I → Mat))) d) = _
  have hwitt : (harrisBallSplitGenerator I d r : I → Mat) =
      Pi.single (M := fun _ : I => Mat) d (witt (splitElement a b)) :=
    (harrisBallSplitGenerator_eq_wittLie (I := I) (d := d) (r := r)).trans
      (harrisWittLie_matrices d r (splitElement a b))
  rw [hwitt]
  refine (congrArg ((witt).symm : Mat → Mat) (@Pi.coe_exp I (fun _ : I => Mat) _ _ _
    (fun _ => FiniteDimensional.complete ℂ Mat)
    (t • Pi.single (M := fun _ : I => Mat) d (witt (splitElement a b))) d)).trans ?_
  change (witt).symm (exp (t • Pi.single (M := fun _ : I => Mat) d (witt (splitElement a b)) d)) = _
  rw [Pi.single_eq_same]
  have hsmul : witt (t • splitElement a b) = t • witt (splitElement a b) :=
    ((witt).toLinearMap.restrictScalars ℝ).map_smul t (splitElement a b)
  rw [← hsmul]
  refine (congrArg ((witt).symm : Mat → Mat) (NormedSpace.map_exp witt
    (witt).toLinearMap.continuous_of_finiteDimensional (t • splitElement a b)).symm).trans ?_
  rw [AlgEquiv.symm_apply_apply, splitElement, ← diagonal_smul]
  refine (Matrix.exp_diagonal (t • fun i => (weight a b i : ℂ))).trans ?_
  apply congrArg diagonal
  funext i
  simp only [Pi.exp_def, Pi.smul_apply, Complex.real_smul, ← Complex.ofReal_intCast,
    ← Complex.ofReal_mul, ← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]

private theorem wittDiagonal_mul_single_mul (t : ℝ) (i j : Fin (r + 2)) (c : ℂ) :
    harrisBallWittDiagonal r t * Matrix.single i j c * harrisBallWittDiagonal r (-t) =
      (Real.exp (t * ((weight a b i : ℝ) - (weight a b j : ℝ))) : ℂ) • Matrix.single i j c := by
  ext k l
  simp only [harrisBallWittDiagonal, mul_diagonal, diagonal_mul, Matrix.smul_apply, smul_eq_mul]
  by_cases hk : k = i
  · subst k
    by_cases hl : l = j
    · subst l
      rw [Matrix.single_apply_same, mul_right_comm, ← Complex.ofReal_mul, ← Real.exp_add,
        show t * (weight a b i : ℝ) + -t * (weight a b j : ℝ) =
          t * ((weight a b i : ℝ) - (weight a b j : ℝ)) by ring]
    · simp [Ne.symm hl]
  · simp [Ne.symm hk]

/-- The adjoint action multiplies each Witt matrix unit by the exponential of its split degree. -/
theorem harrisBallBoost_adjoint_witt_single (t : ℝ) (i j : Fin (r + 2)) (c : ℂ) :
    HarrisUnitaryGroup.adjoint (r + 2) I d (boost t)
      (HarrisUnitaryLieAlgebra.mk (harrisWittLie d r (Matrix.single i j c)).matrices) =
    (Real.exp (t * ((weight a b i : ℝ) - (weight a b j : ℝ))) : ℂ) •
      HarrisUnitaryLieAlgebra.mk (harrisWittLie d r (Matrix.single i j c)).matrices := by
  apply HarrisUnitaryLieAlgebra.ext
  rw [HarrisUnitaryLieAlgebra.matrices_smul, HarrisUnitaryLieAlgebra.matrices_mk]
  change (v (boost t) * (harrisWittLie d r (Matrix.single i j c)).matrices *
      v (boost t)⁻¹) =
    (Real.exp (t * ((weight a b i : ℝ) - (weight a b j : ℝ))) : ℂ) •
      (harrisWittLie d r (Matrix.single i j c)).matrices
  rw [harrisWittLie_matrices, ← harrisBallBoost_neg]
  change v (boost t) * Pi.single d (witt (Matrix.single i j c)) * v (boost (-t)) =
    (Real.exp (t * ((weight a b i : ℝ) - (weight a b j : ℝ))) : ℂ) •
      Pi.single d (witt (Matrix.single i j c))
  funext k
  simp only [Pi.mul_apply, Pi.smul_apply]
  by_cases hk : k = d
  · subst k
    rw [Pi.single_eq_same]
    apply (witt).symm.injective
    rw [map_mul, map_mul, map_smul, AlgEquiv.symm_apply_apply,
      harrisBallBoost_matrix_witt, harrisBallBoost_matrix_witt]
    exact wittDiagonal_mul_single_mul t i j c
  · simp [Pi.single_eq_of_ne hk]

end Langlands.Shimura
