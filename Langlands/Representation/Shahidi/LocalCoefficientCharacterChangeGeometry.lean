import Langlands.Representation.Shahidi.JacquetInduced
import Langlands.Representation.Whittaker.CharacterChange
import Langlands.Representation.RankinSelberg.PairFactorEpsilonTransport

/-! # Diagonal conjugation in the two rectangular Jacquet integrals -/

noncomputable section

namespace Langlands.Shahidi

open GeneralLinear Whittaker HarmonicAnalysis MeasureTheory
open scoped NNReal

universe uF

namespace LocalCoefficientCharacterChange

section Matrices

variable {F : Type uF} [Field F]

/-- The diagonal `d_a` in a block, with every entry multiplied by `a ^ r`. -/
def raisedDiagonal (a : Fˣ) (m r : ℕ) : GeneralLinear (m + 1) F :=
  Matrix.GeneralLinearGroup.scalar (Fin (m + 1)) (a ^ r) * characterChangeElement a m

theorem diagonal_blockSum (a : Fˣ) (m n : ℕ) :
    characterChangeElement a (m + 1 + n) =
      blockSum (raisedDiagonal a m (n + 1), characterChangeElement a n) := by
  apply Units.ext
  ext i j
  refine Fin.addCases (m := m + 1) (n := n + 1) (fun k => ?_) (fun k => ?_) i <;>
    refine Fin.addCases (m := m + 1) (n := n + 1) (fun l => ?_) (fun l => ?_) j
  · rw [blockSum_apply_left]
    change (characterChangeElement a (m + 1 + n)).val _ _ =
      (Matrix.diagonal (fun _ : Fin (m + 1) => (↑(a ^ (n + 1)) : F)) *
        (characterChangeElement a m).val) k l
    simp only [characterChangeElement_val, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
      Fin.val_castAdd, Fin.castAdd_inj]
    have he : m + 1 + n - k.val = (n + 1) + (m - k.val) := by omega
    rw [he, pow_add, Units.val_mul]
  · change Matrix.diagonal _ (k.castAdd (n + 1)) (l.natAdd (m + 1)) = _
    rw [blockSum_apply_left_right, Matrix.diagonal_apply_ne _ (by
      intro h
      have := congrArg Fin.val h
      simp only [Fin.val_castAdd, Fin.val_natAdd] at this
      omega)]
  · change Matrix.diagonal _ (k.natAdd (m + 1)) (l.castAdd (n + 1)) = _
    rw [blockSum_apply_right_left, Matrix.diagonal_apply_ne _ (by
      intro h
      have := congrArg Fin.val h
      simp only [Fin.val_castAdd, Fin.val_natAdd] at this
      omega)]
  · rw [blockSum_apply_right]
    simp only [characterChangeElement_val, Matrix.diagonal_apply, Fin.val_natAdd, Fin.natAdd_inj]
    have he : m + 1 + n - (m + 1 + k.val) = n - k.val := by omega
    rw [he]

theorem swapRank_diagonal (a : Fˣ) (m n : ℕ) :
    swapRank (m + 1) (n + 1) F (characterChangeElement a (n + 1 + m)) =
      characterChangeElement a (m + 1 + n) := by
  apply Units.ext
  ext i j
  change (Matrix.diagonal (fun k : Fin (n + 1 + (m + 1)) =>
      ((a ^ (n + 1 + m - k.val) : Fˣ) : F)))
      (Fin.cast (Nat.add_comm (m + 1) (n + 1)) i)
      (Fin.cast (Nat.add_comm (m + 1) (n + 1)) j) = _
  have he : n + 1 + m = m + 1 + n := by omega
  simp only [characterChangeElement_val, Matrix.diagonal_apply, Fin.cast_inj, Fin.val_cast, he]

variable [MeasurableSpace F] [MeasurableAdd₂ F] [MeasurableMul F]

/-- Conjugation on the upper rectangle by the full character-change diagonal. -/
def upperCoordinates (a : Fˣ) (m n : ℕ) :
    Matrix (Fin (m + 1)) (Fin (n + 1)) F ≃ᵐ Matrix (Fin (m + 1)) (Fin (n + 1)) F :=
  rectangularConj (raisedDiagonal a m (n + 1))⁻¹ (characterChangeElement a n)⁻¹

private theorem upper_diagonal_inv (a : Fˣ) (m n : ℕ)
    (X : Matrix (Fin (m + 1)) (Fin (n + 1)) F) :
    upper (m + 1) (n + 1) F X * (characterChangeElement a (m + 1 + n))⁻¹ =
      (characterChangeElement a (m + 1 + n))⁻¹ *
        upper (m + 1) (n + 1) F (upperCoordinates a m n X) := by
  rw [diagonal_blockSum, ← map_inv, Prod.inv_mk]
  exact upper_mul_blockSum _ _ X _ _

private theorem exchanged_diagonal_inv (a : Fˣ) (m n : ℕ)
    (X : Matrix (Fin (n + 1)) (Fin (m + 1)) F) :
    intertwiningUnipotent (m + 1) (n + 1) F X * (characterChangeElement a (m + 1 + n))⁻¹ =
      (characterChangeElement a (m + 1 + n))⁻¹ *
        intertwiningUnipotent (m + 1) (n + 1) F (upperCoordinates a n m X) := by
  have h := congrArg (swapRank (m + 1) (n + 1) F) (upper_diagonal_inv a n m X)
  simpa only [map_mul, map_inv, swapRank_diagonal, intertwiningUnipotent] using h

/-- Moving the full diagonal to the right in the original Jacquet evaluation. -/
theorem sourceWeyl_radical (a : Fˣ) (m n : ℕ)
    (X : Matrix (Fin (n + 1)) (Fin (m + 1)) F) :
    blockWeyl (m + 1) (n + 1) F * intertwiningUnipotent (m + 1) (n + 1) F X =
      blockSum ((characterChangeElement a m)⁻¹, (raisedDiagonal a n (m + 1))⁻¹) *
        (blockWeyl (m + 1) (n + 1) F *
          intertwiningUnipotent (m + 1) (n + 1) F (upperCoordinates a n m X) *
          characterChangeElement a (m + 1 + n)) := by
  apply (mul_left_inj (a := (characterChangeElement a (m + 1 + n))⁻¹)).mp
  simp only [mul_assoc, mul_inv_cancel, mul_one]
  rw [exchanged_diagonal_inv, ← mul_assoc, ← mul_assoc (blockSum _) _,
    ← blockWeyl_conjugate_blockSum]
  rw [inv_mul_cancel_right, ← Prod.inv_mk, map_inv, ← diagonal_blockSum, map_inv,
    swapRank_diagonal]

/-- Moving the same diagonal to the right in the swapped Jacquet evaluation. -/
theorem targetWeyl_radical (a : Fˣ) (m n : ℕ)
    (X : Matrix (Fin (m + 1)) (Fin (n + 1)) F) :
    (blockWeyl (m + 1) (n + 1) F)⁻¹ * upper (m + 1) (n + 1) F X =
      swapRank (m + 1) (n + 1) F
        (blockSum ((characterChangeElement a n)⁻¹, (raisedDiagonal a m (n + 1))⁻¹)) *
        ((blockWeyl (m + 1) (n + 1) F)⁻¹ *
          upper (m + 1) (n + 1) F (upperCoordinates a m n X) *
          characterChangeElement a (m + 1 + n)) := by
  apply (mul_left_inj (a := (characterChangeElement a (m + 1 + n))⁻¹)).mp
  simp only [mul_assoc, mul_inv_cancel, mul_one]
  rw [upper_diagonal_inv, ← mul_assoc, ← mul_assoc (swapRank _ _ _ _) _]
  congr 1
  rw [diagonal_blockSum, ← map_inv, Prod.inv_mk, ← blockWeyl_conjugate_blockSum,
    mul_assoc, inv_mul_cancel_left]

variable [TopologicalSpace F] [IsTopologicalRing F]

theorem upperJacquetKernel_scale (a : Fˣ) (m n : ℕ) (ψ : UnitaryAdditiveCharacter F)
    (X : Matrix (Fin (m + 1)) (Fin (n + 1)) F) :
    upperJacquetKernel m n (ψ.scale a) X =
      upperJacquetKernel m n ψ (upperCoordinates a m n X) := by
  have hc : characterChangeConj a (m + 1 + n)
      (upperToUnipotent (m + 1) (n + 1) F (Multiplicative.ofAdd X)) =
      upperToUnipotent (m + 1) (n + 1) F (Multiplicative.ofAdd (upperCoordinates a m n X)) := by
    apply Subtype.ext
    rw [characterChangeConj_val]
    change characterChangeElement a (m + 1 + n) * upper (m + 1) (n + 1) F X *
        (characterChangeElement a (m + 1 + n))⁻¹ = _
    rw [mul_assoc, upper_diagonal_inv, mul_inv_cancel_left]
    rfl
  unfold upperJacquetKernel upperCharacter
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, ← hc, standardCharacter_characterChangeConj]

theorem intertwiningJacquetKernel_scale (a : Fˣ) (m n : ℕ) (ψ : UnitaryAdditiveCharacter F)
    (X : Matrix (Fin (n + 1)) (Fin (m + 1)) F) :
    intertwiningJacquetKernel m n (ψ.scale a) X =
      intertwiningJacquetKernel m n ψ (upperCoordinates a n m X) := by
  have hc : characterChangeConj a (m + 1 + n)
      (intertwiningToUnipotent (m + 1) (n + 1) F (Multiplicative.ofAdd X)) =
      intertwiningToUnipotent (m + 1) (n + 1) F
        (Multiplicative.ofAdd (upperCoordinates a n m X)) := by
    apply Subtype.ext
    rw [characterChangeConj_val]
    change characterChangeElement a (m + 1 + n) * intertwiningUnipotent (m + 1) (n + 1) F X *
        (characterChangeElement a (m + 1 + n))⁻¹ = _
    rw [mul_assoc, exchanged_diagonal_inv, mul_inv_cancel_left]
    rfl
  unfold intertwiningJacquetKernel intertwiningCharacter
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, ← hc, standardCharacter_characterChangeConj]

end Matrices

end LocalCoefficientCharacterChange
end Langlands.Shahidi
