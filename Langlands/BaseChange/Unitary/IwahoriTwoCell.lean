import Langlands.BaseChange.Unitary.PrincipalSeriesMiddleStep

/-! # Two-coordinate Iwahori cell identities -/

noncomputable section

set_option autoImplicit false

open Matrix ValuativeRel

namespace Langlands.GeneralLinear

variable {F : Type*} [Field F]

/-- The lower unitriangular element with entry `a` below the diagonal. -/
def lowerRootTwo (a : F) : GL (Fin 2) F :=
  ⟨!![1, 0; a, 1], !![1, 0; -a, 1], by rw [mul_fin_two, one_fin_two]; simp,
    by rw [mul_fin_two, one_fin_two]; simp⟩

theorem lowerRootTwo_val (a : F) : (lowerRootTwo a).val = !![1, 0; a, 1] := rfl

theorem lowerRootTwo_inv_val (a : F) : ((lowerRootTwo a)⁻¹).val = !![1, 0; -a, 1] := rfl

theorem swapTwo_conj_upperRoot (a : F) :
    swapTwo⁻¹ * upperRoot a * swapTwo = lowerRootTwo a := by
  apply Units.ext
  rw [swapTwo_inv, Units.val_mul, Units.val_mul, swapTwo_val, upperRoot_val,
    lowerRootTwo_val, mul_fin_two, mul_fin_two]
  simp

theorem lowerRootTwo_mem_unitaryTwo (σ : F ≃+* F) {a : F} (ha : σ a = -a) :
    lowerRootTwo a ∈ unitaryTwo σ := by
  rw [← swapTwo_conj_upperRoot]
  exact mul_mem (mul_mem (inv_mem (swapTwo_mem_unitaryTwo σ)) (upperRoot_mem_unitaryTwo σ ha))
    (swapTwo_mem_unitaryTwo σ)

theorem lowerRootTwo_mem_integralMatrices [ValuativeRel F] {a : F}
    (ha : a ∈ (valuation F).integer) :
    lowerRootTwo a ∈ BaseChange.Unitary.integralMatrices F 2 := by
  rw [BaseChange.Unitary.mem_integralMatrices_iff]
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · rw [lowerRootTwo_val]
    fin_cases i <;> fin_cases j <;> simp [ha]
  · rw [lowerRootTwo_inv_val]
    fin_cases i <;> fin_cases j <;> simp [ha]

/-- The diagonal factor for the Bruhat cell with nonzero lower entry `a`. -/
def twoCellDiagonal (a : Fˣ) : GL (Fin 2) F :=
  Iwasawa.diagonalUnits ![-a⁻¹, a]

theorem twoCellDiagonal_val (a : Fˣ) :
    (twoCellDiagonal a).val = !![-(a : F)⁻¹, 0; 0, (a : F)] := by
  rw [twoCellDiagonal, Iwasawa.diagonalUnits_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem twoCellDiagonal_inv_val (a : Fˣ) :
    ((twoCellDiagonal a)⁻¹).val = !![-(a : F), 0; 0, (a : F)⁻¹] := by
  rw [twoCellDiagonal, ← map_inv, Iwasawa.diagonalUnits_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem twoCellDiagonal_mem_unitaryTwo (σ : F ≃+* F) {a : Fˣ}
    (ha : σ (a : F) = -(a : F)) :
    twoCellDiagonal a ∈ unitaryTwo σ := by
  rw [mem_unitaryTwo]
  apply Units.ext
  ext i j
  rw [revTwist_entry, twoCellDiagonal_inv_val, twoCellDiagonal_val]
  fin_cases i <;> fin_cases j <;> simp [Fin.rev, ha]

theorem twoCellDiagonal_mem_integralMatrices [ValuativeRel F] {a : Fˣ}
    (ha : valuation F (a : F) = 1) :
    twoCellDiagonal a ∈ BaseChange.Unitary.integralMatrices F 2 := by
  have h : (a : F) ∈ (valuation F).integer := ha.le
  have hi : (a : F)⁻¹ ∈ (valuation F).integer := by
    change valuation F (a : F)⁻¹ ≤ 1
    rw [map_inv₀, ha, inv_one]
  rw [BaseChange.Unitary.mem_integralMatrices_iff]
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · rw [twoCellDiagonal_val]
    fin_cases i <;> fin_cases j <;> simp [h, hi]
  · rw [twoCellDiagonal_inv_val]
    fin_cases i <;> fin_cases j <;> simp [h, hi]

/-- The lower root element at a nonzero parameter is in the finite reflection cell. -/
theorem lowerRootTwo_eq_finite_cell {a : F} (ha : a ≠ 0) :
    lowerRootTwo a =
      upperRoot a⁻¹ * (twoCellDiagonal (Units.mk0 a ha) * swapTwo) * upperRoot a⁻¹ := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, Units.val_mul, lowerRootTwo_val, upperRoot_val,
    twoCellDiagonal_val, swapTwo_val, mul_fin_two, mul_fin_two, mul_fin_two]
  simp [ha]

/-- The involution exchanging the two endpoints of the affine wall. -/
def affineSwapTwo (π : Fˣ) : GL (Fin 2) F := torusTwo π⁻¹ * swapTwo

theorem affineSwapTwo_val (π : Fˣ) :
    (affineSwapTwo π).val = !![0, (π : F)⁻¹; (π : F), 0] := by
  rw [affineSwapTwo, Units.val_mul, torusTwo_val, swapTwo_val, mul_fin_two]
  simp

theorem affineSwapTwo_mul_self (π : Fˣ) : affineSwapTwo π * affineSwapTwo π = 1 := by
  apply Units.ext
  rw [Units.val_mul, affineSwapTwo_val, mul_fin_two, Units.val_one, one_fin_two]
  simp

theorem affineSwapTwo_inv (π : Fˣ) : (affineSwapTwo π)⁻¹ = affineSwapTwo π := by
  calc
    (affineSwapTwo π)⁻¹ = (affineSwapTwo π)⁻¹ * (affineSwapTwo π * affineSwapTwo π) := by
      rw [affineSwapTwo_mul_self, mul_one]
    _ = affineSwapTwo π := by rw [← mul_assoc, inv_mul_cancel, one_mul]

theorem affineSwapTwo_mem_unitaryTwo (σ : F ≃+* F) {π : Fˣ} (hπ : σ (π : F) = π) :
    affineSwapTwo π ∈ unitaryTwo σ := by
  exact mul_mem (torusTwo_mem_unitaryTwo σ (by rw [Units.val_inv_eq_inv_val, map_inv₀, hπ]))
    (swapTwo_mem_unitaryTwo σ)

theorem affineSwapTwo_conj_lowerRootTwo (π : Fˣ) (a : F) :
    (affineSwapTwo π)⁻¹ * lowerRootTwo a * affineSwapTwo π =
      upperRoot ((π : F)⁻¹ * (π : F)⁻¹ * a) := by
  apply Units.ext
  rw [affineSwapTwo_inv, Units.val_mul, Units.val_mul, affineSwapTwo_val, lowerRootTwo_val,
    upperRoot_val, mul_fin_two, mul_fin_two]
  simp
  ring

/-- The upper root element at a nonzero parameter is in the scaled reflection cell.
The diagonal has unit entries when the parameter times the wall scale has valuation one. -/
theorem upperRoot_eq_affine_cell (π : Fˣ) {b : F} (hb : b ≠ 0) :
    upperRoot b =
      lowerRootTwo b⁻¹ * (twoCellDiagonal (-(Units.mk0 b hb * π)⁻¹) * affineSwapTwo π) *
        lowerRootTwo b⁻¹ := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, Units.val_mul, upperRoot_val, lowerRootTwo_val,
    twoCellDiagonal_val, affineSwapTwo_val, mul_fin_two, mul_fin_two, mul_fin_two]
  simp [_root_.mul_inv_rev, mul_assoc]
  field_simp [hb, Units.ne_zero π]
  simp

end Langlands.GeneralLinear
