import Langlands.Endoscopy.Weighted.FoldedLift
import Langlands.Endoscopy.Weighted.ResidualLift

/-! # Pinned products for the three adjacent neutral cases -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.FoldedLift
open Matrix
open scoped MatrixGroups
variable {K : Type*} [Field K]

private theorem matrix_ext {a b : SL(3, K)} (h : a.val = b.val) : a = b := Subtype.ext h

private theorem val_mul (a b : SL(3, K)) : (a * b).val = a.val * b.val := rfl

/-- The coroot in the rank one source. -/
def diagonal (t : Kˣ) : SL(2, K) :=
  ⟨!![(t : K), 0; 0, (↑t⁻¹ : K)], by simp [det_fin_two]⟩

def firstCoroot (t : Kˣ) : SL(3, K) :=
  ⟨!![(t : K), 0, 0; 0, (↑t⁻¹ : K), 0; 0, 0, 1], by simp [det_fin_three]⟩

def secondCoroot (t : Kˣ) : SL(3, K) :=
  ⟨!![1, 0, 0; 0, (t : K), 0; 0, 0, (↑t⁻¹ : K)], by simp [det_fin_three]⟩

private def high (t : Kˣ) : SL(3, K) :=
  ⟨!![(t : K), 0, 0; 0, 1, 0; 0, 0, (↑t⁻¹ : K)], by simp [det_fin_three]⟩

/-- The common product of the simple coroots at the same parameter. -/
def highest : Kˣ →* SL(3, K) where
  toFun := high
  map_one' := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [high, one_apply]
  map_mul' a b := by
    apply matrix_ext
    rw [val_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [high, mul_apply, Fin.sum_univ_succ, mul_comm]

theorem simple_product (a : Kˣ) : firstCoroot a * secondCoroot a = highest a := by
  change _ = high a
  apply matrix_ext
  rw [val_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [firstCoroot, secondCoroot, high, mul_apply, Fin.sum_univ_succ]

/-- The three inversion factors using the special data. -/
def special (a : Kˣ) : SL(3, K) := firstCoroot a * secondCoroot a * highest a

theorem special_eq (a : Kˣ) : special a = highest (a ^ 2) := by
  rw [special, simple_product, pow_two, map_mul]

theorem reflect (a : Kˣ) : longest K * highest a = highest a⁻¹ * longest K := by
  change longest K * high a = high a⁻¹ * longest K
  apply matrix_ext
  rw [val_mul, val_mul, longest_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [high, mul_apply, Fin.sum_univ_succ]

private def block (m : SL(2, K)) : SL(3, K) :=
  ⟨!![m 0 0, 0, m 0 1; 0, 1, 0; m 1 0, 0, m 1 1], by
    have h := m.property
    rw [det_fin_two] at h
    simpa [det_fin_three] using h⟩

/-- The homomorphism for the highest root. -/
def corner : SL(2, K) →* SL(3, K) where
  toFun := block
  map_one' := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [block, one_apply]
  map_mul' m n := by
    apply matrix_ext
    rw [val_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [block, mul_apply, Fin.sum_univ_succ]

private theorem corner_val (m : SL(2, K)) :
    (corner m).val = !![m 0 0, 0, m 0 1; 0, 1, 0; m 1 0, 0, m 1 1] := rfl

theorem corner_diagonal (t : Kˣ) : corner (diagonal t) = highest t := by
  change _ = high t
  apply matrix_ext
  rw [corner_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagonal, high]

theorem corner_lift (K : Type*) [Field K] :
    longest K = secondCoroot (-1 : Kˣ) * corner (reflection K) := by
  apply matrix_ext
  rw [longest_val, val_mul, corner_val]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [secondCoroot, reflection, mul_apply, Fin.sum_univ_succ]

theorem corner_commute (a b : Kˣ) : secondCoroot a * highest b = highest b * secondCoroot a := by
  change secondCoroot a * high b = high b * secondCoroot a
  apply matrix_ext
  rw [val_mul, val_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [high, secondCoroot, mul_comm, mul_apply, Fin.sum_univ_succ]

/-- Comparison with the lift for the doubled centralizer root. -/
theorem compare_corner (a b : Kˣ) :
    special a * longest K =
      highest (a ^ 2 / b) * secondCoroot (-1 : Kˣ) * corner (diagonal b * reflection K) := by
  rw [map_mul, corner_diagonal, ← mul_assoc, mul_assoc _ (secondCoroot _) (highest _),
    corner_commute, ← mul_assoc, ← map_mul, div_mul_cancel, special_eq, corner_lift, mul_assoc]

variable [CharZero K]

theorem pinned_diagonal (t : Kˣ) : pinned K (diagonal t) = highest (t ^ 2) := by
  apply matrix_ext
  change pinnedMatrix (diagonal t).val = (high (t ^ 2)).val
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pinnedMatrix, diagonal, high]

def twoUnit (K : Type*) [Field K] [CharZero K] : Kˣ := Units.mk0 2 two_ne_zero

theorem highest_two (K : Type*) [Field K] [CharZero K] : highest (twoUnit K) = two K := by
  change high _ = _
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [high, twoUnit, two, one_div]

/-- The folded lift at the positive centralizer root. -/
theorem folded_product (b : Kˣ) :
    pinned K (diagonal b * reflection K) = highest (b ^ 2 / twoUnit K) * longest K := by
  rw [map_mul, pinned_diagonal, reflection_eq, div_eq_mul_inv, map_mul, map_inv,
    highest_two, mul_assoc]

theorem conjugate_folded (m b : Kˣ) :
    highest m * pinned K (diagonal b * reflection K) * (highest m)⁻¹ =
      highest (m ^ 2 * (b ^ 2 / twoUnit K)) * longest K := by
  rw [folded_product, ← map_inv, mul_assoc, mul_assoc, reflect, inv_inv, ← mul_assoc,
    ← mul_assoc, ← map_mul, ← map_mul, pow_two m, mul_right_comm]

/-- At the omitted row the remaining ratio includes two. -/
theorem compare_omitted (a b : Kˣ) :
    special a * longest K =
      highest (twoUnit K * (a / b) ^ 2) * pinned K (diagonal b * reflection K) := by
  rw [special_eq, folded_product, ← mul_assoc, ← map_mul, div_pow, mul_comm (twoUnit K),
    mul_assoc _ (twoUnit K), mul_comm (twoUnit K), div_mul_cancel, div_mul_cancel]

theorem compare_divided (a b : Kˣ) :
    special a * highest (twoUnit K)⁻¹ * longest K =
      highest (a / b) * pinned K (diagonal b * reflection K) * (highest (a / b))⁻¹ := by
  rw [special_eq, ← map_mul, conjugate_folded, div_pow, ← mul_div_assoc, div_mul_cancel,
    div_eq_mul_inv]

variable {E : Type*} [NormedField E] [CharZero E]

theorem residual_two (r : RootFactor E) (hr : r.kind = .doubled) (d : Eˣ) :
    r.residualLift 1 d = twoUnit E := by
  apply Units.ext
  change r.residualArgument 1 d = 2
  rw [r.residual_at_one, hr]

/-- On the doubled row with norm one, use multiplicity minus one for
the residual lift. The conjugating element needs no square root of two. -/
theorem compare_doubled (r : RootFactor E) (hr : r.kind = .doubled) (d m : Eˣ)
    (j : E →+* K) :
    special (Units.map j.toMonoidHom r.a) *
      highest (Units.map j.toMonoidHom (r.residualLift 1 d))⁻¹ * longest K =
      highest (Units.map j.toMonoidHom m) *
      pinned K (diagonal (Units.map j.toMonoidHom (r.a / m)) * reflection K) *
      (highest (Units.map j.toMonoidHom m))⁻¹ := by
  have h : Units.map j.toMonoidHom (twoUnit E) = twoUnit K := by
    apply Units.ext
    change j 2 = 2
    exact map_ofNat j 2
  rw [residual_two _ hr, h, compare_divided _ (Units.map j.toMonoidHom (r.a / m)),
    ← map_div, div_div_cancel]

end Langlands.Endoscopy.Weighted.FoldedLift
