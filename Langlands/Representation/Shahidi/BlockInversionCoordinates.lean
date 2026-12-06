import Langlands.Group.GL.InversionUnipotentHaar
import Langlands.Representation.Shahidi.Geometry
import Langlands.Representation.Shahidi.OpenCellThreeBlockCoordinates

/-! # Inversion coordinates of the two-block swap -/

namespace Langlands.Shahidi

open GeneralLinear

variable {a b : ℕ}

private theorem blockWeylPermutation_inv_val (k : Fin (a + b)) :
    ((blockWeylPermutation a b)⁻¹ k).val =
      if k.val < a then b + k.val else k.val - a := by
  simpa only [Equiv.Perm.inv_def, Nat.add_comm] using OpenCell.blockWeylPermutation_symm_val a b k

private theorem reversedByRotation_iff {l r i j : ℕ} (hj : j < l + r) :
    (i < j ∧ (if j < l then r + j else j - l) < (if i < l then r + i else i - l)) ↔
      i < l ∧ l ≤ j := by
  by_cases hi : i < l <;> by_cases hjl : j < l
  · simp only [hi, hjl, ite_true, true_and, Nat.not_le_of_lt hjl, iff_false]
    omega
  · simp only [hi, hjl, ite_true, ite_false, true_and, Nat.le_of_not_gt hjl, iff_true]
    constructor <;> omega
  · simp only [hi, hjl, ite_true, ite_false, false_and, iff_false]
    omega
  · simp only [hi, hjl, ite_false, false_and, iff_false]
    rintro ⟨hij, hji⟩
    have hai := Nat.sub_add_cancel (Nat.le_of_not_gt hi)
    have haj := Nat.sub_add_cancel (Nat.le_of_not_gt hjl)
    omega

/-- In the source block order the inverted positive roots are the pairs from the
first block to the second. -/
theorem isInversionRoot_blockWeylPermutation_iff (i j : Fin (a + b)) :
    IsInversionRoot (blockWeylPermutation a b) (i, j) ↔ i.val < a ∧ a ≤ j.val := by
  simp only [IsInversionRoot, Fin.lt_def, blockWeylPermutation_inv_val]
  exact reversedByRotation_iff j.isLt

/-- The integration roots for the block swap are the entries from the first to the second
block in the exchanged block order. -/
theorem isInversionRoot_blockWeylPermutation_inv_iff (i j : Fin (a + b)) :
    IsInversionRoot (blockWeylPermutation a b)⁻¹ (i, j) ↔ i.val < b ∧ b ≤ j.val := by
  simp only [IsInversionRoot, inv_inv, Fin.lt_def, OpenCell.blockWeylPermutation_val]
  exact reversedByRotation_iff ((Nat.add_comm a b) ▸ j.isLt)

/-- The rectangular indices in the order `(b, a)` are the roots of the integration
unipotent for the source block order `(a, b)`. -/
def intertwiningRootEquiv (a b : ℕ) :
    Fin b × Fin a ≃ InversionRoot (blockWeylPermutation a b)⁻¹ where
  toFun p := ⟨(Fin.cast (Nat.add_comm b a) (p.1.castAdd a),
      Fin.cast (Nat.add_comm b a) (p.2.natAdd b)),
    (isInversionRoot_blockWeylPermutation_inv_iff _ _).2 ⟨p.1.isLt, by simp⟩⟩
  invFun p :=
    let hp := (isInversionRoot_blockWeylPermutation_inv_iff _ _).1 p.property
    (⟨p.val.1.val, hp.1⟩, ⟨p.val.2.val - b, by have := p.val.2.isLt; omega⟩)
  left_inv p := by
    ext <;> simp
  right_inv p := by
    apply Subtype.ext
    have hp := (isInversionRoot_blockWeylPermutation_inv_iff _ _).1 p.property
    ext <;> simp [hp.2]

variable {F : Type*} [Field F] [TopologicalSpace F] [IsTopologicalRing F]

/-- The matrix built from the inversion coordinates is the exchanged upper radical
matrix used for the rectangular intertwining integral. -/
theorem inversionCoordinates_symm_eq_intertwiningUnipotent (X : Matrix (Fin b) (Fin a) F) :
    ((inversionCoordinates (blockWeylPermutation a b)⁻¹).symm
      (fun p => X ((intertwiningRootEquiv a b).symm p).1
        ((intertwiningRootEquiv a b).symm p).2)).val = intertwiningUnipotent a b F X := by
  apply Units.ext
  ext i j
  rw [inversionCoordinates_symm_entry]
  obtain ⟨i, rfl⟩ := (finCongr (Nat.add_comm b a)).surjective i
  obtain ⟨j, rfl⟩ := (finCongr (Nat.add_comm b a)).surjective j
  change _ = upper b a F X i j
  induction i using Fin.addCases <;> induction j using Fin.addCases
  · simp [isInversionRoot_blockWeylPermutation_inv_iff, not_le_of_gt ‹Fin b›.isLt]
  · rename_i i j
    have h := (intertwiningRootEquiv a b (i, j)).property
    change IsInversionRoot (blockWeylPermutation a b)⁻¹
      ((finCongr (Nat.add_comm b a)) (i.castAdd a),
        (finCongr (Nat.add_comm b a)) (j.natAdd b)) at h
    rw [dite_eq_left h, upper_first_second]
    change X ((intertwiningRootEquiv a b).symm (intertwiningRootEquiv a b (i, j))).1
      ((intertwiningRootEquiv a b).symm (intertwiningRootEquiv a b (i, j))).2 = X i j
    rw [Equiv.symm_apply_apply]
  · rename_i i j
    have hn : ¬ IsInversionRoot (blockWeylPermutation a b)⁻¹
        ((finCongr (Nat.add_comm b a)) (i.natAdd b),
          (finCongr (Nat.add_comm b a)) (j.castAdd a)) := by
      rw [isInversionRoot_blockWeylPermutation_inv_iff]
      exact fun h => (Nat.not_le_of_lt j.isLt) h.2
    have hne : (finCongr (Nat.add_comm b a)) (i.natAdd b) ≠
        (finCongr (Nat.add_comm b a)) (j.castAdd a) := by
      intro h
      have hval := congrArg Fin.val h
      have hj := j.isLt
      change b + i.val = j.val at hval
      omega
    rw [dite_eq_right hn, ite_eq_right hne, upper_second_first]
  · simp [isInversionRoot_blockWeylPermutation_inv_iff]

end Langlands.Shahidi
