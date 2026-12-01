import Langlands.Group.GL.UpperBruhatProof
import Langlands.Group.GL.UpperBruhatCoordinatesProof

/-! # Invertible projections of the matrix adjoint action -/

namespace Langlands.BaseChange

open Matrix GeneralLinear

universe u

/-- Strictly lower matrix entries in the standard ordering. -/
abbrev LowerMatrixEntry (n : ℕ) := {p : Fin n × Fin n // p.2 < p.1}

variable {F : Type u} [Field F] {n : ℕ}

/-- Project the adjoint action to the strictly lower entries. The input is
supported on entries that are strictly lower in the ordering given by `w`. -/
def adjointLowerMinor (g : GeneralLinear n F) (w : Equiv.Perm (Fin n)) :
    Matrix (LowerMatrixEntry n) (LowerMatrixEntry n) F :=
  fun i j => g i.val.1 (w.symm j.val.1) * g⁻¹ (w.symm j.val.2) i.val.2

private def upperAdjointMinor (b : GeneralLinear n F) (w : Equiv.Perm (Fin n)) :
    Matrix (LowerMatrixEntry n) (LowerMatrixEntry n) F :=
  fun i j => b (w.symm i.val.1) (w.symm j.val.1) * b⁻¹ (w.symm j.val.2) (w.symm i.val.2)

private theorem det_upperAdjointMinor_ne_zero (b : upperTriangularSubgroup n F)
    (w : Equiv.Perm (Fin n)) : (upperAdjointMinor b.val w).det ≠ 0 := by
  let key (i : LowerMatrixEntry n) := toLex (w.symm i.val.1, OrderDual.toDual (w.symm i.val.2))
  have hkey : Function.Injective key := by
    intro i j h
    have hp := Prod.mk.inj (toLex.injective h)
    exact Subtype.ext (Prod.ext (w.symm.injective hp.1) (w.symm.injective (OrderDual.toDual.injective hp.2)))
  let entryOrder : LinearOrder (LowerMatrixEntry n) := LinearOrder.lift' key hkey
  have hb : b.val.val.IsUpperTriangular := b.property
  have hc : (b.val⁻¹ : GeneralLinear n F).val.IsUpperTriangular := (b⁻¹).property
  have htri : @Matrix.IsUpperTriangular (LowerMatrixEntry n) F _
      entryOrder.toLT (upperAdjointMinor b.val w) := by
    intro i j hj
    change key j < key i at hj
    rcases Prod.Lex.toLex_lt_toLex.mp hj with h | ⟨_, h⟩
    · exact mul_eq_zero_of_left (hb h) _
    · exact mul_eq_zero_of_right _ (hc (OrderDual.toDual_lt_toDual.mp h))
  rw [@Matrix.det_of_isUpperTriangular (LowerMatrixEntry n) F
    (upperAdjointMinor b.val w) _ _ _ entryOrder htri]
  exact Finset.prod_ne_zero_iff.mpr fun i _ =>
    mul_ne_zero (UpperBruhatCoordinates.diag_ne_zero_of_upper _ hb _)
      (UpperBruhatCoordinates.diag_ne_zero_of_upper _ hc _)

private theorem adjointLowerMinor_mul_left_upper (a : upperTriangularSubgroup n F)
    (g : GeneralLinear n F) (w : Equiv.Perm (Fin n)) :
    adjointLowerMinor (a.val * g) w = adjointLowerMinor a.val 1 * adjointLowerMinor g w := by
  ext i j
  let f (p : Fin n × Fin n) :=
    (a.val i.val.1 p.1 * a.val⁻¹ p.2 i.val.2) * (g p.1 (w.symm j.val.1) * g⁻¹ (w.symm j.val.2) p.2)
  have ha : a.val.val.IsUpperTriangular := a.property
  have hb : (a.val⁻¹ : GeneralLinear n F).val.IsUpperTriangular := (a⁻¹).property
  have hz (p : Fin n × Fin n) (hp : ¬ p.2 < p.1) : f p = 0 := by
    by_cases h : p.1 < i.val.1
    · dsimp only [f]
      rw [show a.val i.val.1 p.1 = 0 from ha h, zero_mul, zero_mul]
    · have h' : i.val.2 < p.2 := i.property.trans_le ((le_of_not_gt h).trans (le_of_not_gt hp))
      dsimp only [f]
      rw [show a.val⁻¹ p.2 i.val.2 = 0 from hb h', mul_zero, zero_mul]
  calc
    _ = ∑ p : Fin n × Fin n, f p := by
      simp only [adjointLowerMinor, _root_.mul_inv_rev, Units.val_mul, Matrix.mul_apply,
        Finset.sum_mul, Finset.mul_sum, Fintype.sum_prod_type, f]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    _ = ∑ p : LowerMatrixEntry n, f p.val := by
      rw [← Finset.sum_subtype (Finset.univ.filter fun p : Fin n × Fin n => p.2 < p.1)
        (by simp) f]
      exact (Finset.sum_subset (Finset.filter_subset _ _) fun p _ hp =>
        hz p (by simpa using hp)).symm
    _ = _ := rfl

private theorem adjointLowerMinor_permutation_mul (w : Equiv.Perm (Fin n)) (b : GeneralLinear n F) :
    adjointLowerMinor (permutation n F w * b) w = upperAdjointMinor b w := by
  ext i j
  simp only [adjointLowerMinor, upperAdjointMinor, permutation_mul_entry, _root_.mul_inv_rev,
    permutation_inv, mul_permutation_entry]
  rfl

/-- Each invertible frame has an input ordering for which the projected
adjoint matrix is invertible. -/
def GeneralLinearAdjointLowerMinorStatement : Prop :=
  ∀ (F : Type u) [Field F] (n : ℕ) (g : GeneralLinear n F),
    ∃ w : Equiv.Perm (Fin n), (adjointLowerMinor g w).det ≠ 0

/-- Use a Bruhat permutation to select the lower entries in the input frame. -/
theorem generalLinearAdjointLowerMinor : GeneralLinearAdjointLowerMinorStatement.{u} := by
  intro F _ n g
  obtain ⟨a, b, w, ha, hb, rfl⟩ := fieldUpperBruhatFactorizationTheorem F n g
  let A : upperTriangularSubgroup n F := ⟨a, ha⟩
  let B : upperTriangularSubgroup n F := ⟨b, hb⟩
  refine ⟨w, ?_⟩
  rw [mul_assoc, adjointLowerMinor_mul_left_upper A, adjointLowerMinor_permutation_mul, Matrix.det_mul]
  exact mul_ne_zero (det_upperAdjointMinor_ne_zero A 1) (det_upperAdjointMinor_ne_zero B w)

end Langlands.BaseChange
