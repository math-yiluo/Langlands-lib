import Langlands.Endoscopy.Nonstandard.LatticeCoefficient

/-! # Relative index via a common subgroup -/

namespace Langlands.Endoscopy.Nonstandard

open AddSubgroup

/-- The relative index is positive and may be computed using any common subgroup
of finite index in both groups. -/
theorem relativeIndex_formula (V : Type*) [AddCommGroup V] : RelativeIndexStatement V := by
  intro A B hAB
  unfold relativeIndex
  constructor
  · exact div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hAB.2.relIndex_ne_zero))
      (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hAB.1.relIndex_ne_zero))
  · intro C hCA hCB hfinA _
    have hC : C ≤ A ⊓ B := le_inf hCA hCB
    have hne : (C.relIndex (A ⊓ B) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (mt (relIndex_eq_zero_of_le_right inf_le_left) hfinA.relIndex_ne_zero)
    rw [← relIndex_mul_relIndex C (A ⊓ B) A hC inf_le_left,
      ← relIndex_mul_relIndex C (A ⊓ B) B hC inf_le_right,
      inf_relIndex_left, inf_relIndex_right, Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ hne]

end Langlands.Endoscopy.Nonstandard
