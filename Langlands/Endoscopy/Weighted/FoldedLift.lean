import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # The Springer lift on an adjacent pair of simple roots -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.FoldedLift
open Matrix
open scoped MatrixGroups

variable (K : Type*) [Field K]

/-- The pinned reflection in rank one. -/
def reflection : SL(2, K) := ⟨!![0, 1; -1, 0], by simp [det_fin_two]⟩

/-- The two simple lifts in the standard pinning of `SL₃`. -/
def first : SL(3, K) := ⟨!![0, 1, 0; -1, 0, 0; 0, 0, 1], by simp [det_fin_three]⟩

def second : SL(3, K) := ⟨!![1, 0, 0; 0, 0, 1; 0, -1, 0], by simp [det_fin_three]⟩

def longest : SL(3, K) := first K * second K * first K

theorem longest_val : (longest K).val = !![0, 0, 1; 0, -1, 0; 1, 0, 0] := by
  rw [longest, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [first, second, mul_apply, Fin.sum_univ_succ]

theorem braid : longest K = second K * first K * second K := by
  apply Subtype.ext
  rw [longest_val, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [first, second, mul_apply, Fin.sum_univ_succ]

variable {K} [CharZero K]

/-- Adjoint representation conjugated by the diagonal matrix `(1,2,2)`. -/
def pinnedMatrix (m : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin 3) (Fin 3) K :=
  !![m 0 0 ^ 2, m 0 0 * m 0 1, m 0 1 ^ 2 / 2;
     2 * m 0 0 * m 1 0, m 0 0 * m 1 1 + m 0 1 * m 1 0, m 0 1 * m 1 1;
     2 * m 1 0 ^ 2, 2 * m 1 0 * m 1 1, m 1 1 ^ 2]

theorem det_pinnedMatrix (m : Matrix (Fin 2) (Fin 2) K) :
    (pinnedMatrix m).det = m.det ^ 3 := by
  simp [pinnedMatrix, det_fin_three, det_fin_two]
  ring

omit [CharZero K] in
theorem pinnedMatrix_one : pinnedMatrix (1 : Matrix (Fin 2) (Fin 2) K) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pinnedMatrix, one_apply]

set_option maxHeartbeats 800000 in
theorem pinnedMatrix_mul (m n : Matrix (Fin 2) (Fin 2) K) :
    pinnedMatrix (m * n) = pinnedMatrix m * pinnedMatrix n := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pinnedMatrix, mul_apply, Fin.sum_univ_succ] <;> ring

variable (K)

def pinned : SL(2, K) →* SL(3, K) where
  toFun m := ⟨pinnedMatrix m.val, by rw [det_pinnedMatrix, m.property, one_pow]⟩
  map_one' := Subtype.ext pinnedMatrix_one
  map_mul' m n := Subtype.ext (pinnedMatrix_mul m.val n.val)

theorem pinned_upper (x : K) :
    (pinned K ⟨!![1, x; 0, 1], by simp [det_fin_two]⟩).val =
      !![1, x, x ^ 2 / 2; 0, 1, x; 0, 0, 1] := by
  change pinnedMatrix !![1, x; 0, 1] = _
  simp [pinnedMatrix]

/-- The highest coroot evaluated at two. -/
def two : SL(3, K) :=
  ⟨!![2, 0, 0; 0, 1, 0; 0, 0, 1 / 2], by norm_num [det_fin_three]⟩

/-- The pinned lift in the folded group differs by the highest coroot at one half. -/
theorem reflection_eq : pinned K (reflection K) = (two K)⁻¹ * longest K := by
  rw [eq_inv_mul_iff_mul_eq]
  apply Subtype.ext
  rw [longest_val, SpecialLinearGroup.coe_mul]
  change (two K).val * pinnedMatrix (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) K) = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [two, pinnedMatrix, mul_apply, Fin.sum_univ_succ]

end Langlands.Endoscopy.Weighted.FoldedLift
