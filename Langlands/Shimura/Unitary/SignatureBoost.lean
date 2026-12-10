import Mathlib.Analysis.Matrix.Order

/-!
# Hermitian representatives in split signature

A rectangular matrix occurs as the upper-right block of a positive definite
matrix preserving the split signature form. The other blocks are obtained
from the positive square root of the negative block Gram matrix.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace Langlands.Shimura

noncomputable section

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

local notation "Cross" => Matrix α β ℂ
local notation "Full" => Matrix (α ⊕ β) (α ⊕ β) ℂ

/-- The two diagonal blocks of the signature form are \(1\) and \(-1\). -/
def signatureSplitForm (α β : Type*) [DecidableEq α] [DecidableEq β] :
    Matrix (α ⊕ β) (α ⊕ β) ℂ :=
  fromBlocks 1 0 0 (-1)

theorem signatureSplitForm_mul_self : signatureSplitForm α β * signatureSplitForm α β = 1 := by
  simp [signatureSplitForm, fromBlocks_multiply]

/-- The positive square root of \(1+B^*B\). -/
def signatureBoostLower (B : Cross) : Matrix β β ℂ :=
  CFC.sqrt (1 + Bᴴ * B)

omit [DecidableEq α] in
private theorem posDef_one_add_conjTranspose_mul_self (B : Cross) :
    (1 + Bᴴ * B).PosDef :=
  PosDef.one.add_posSemidef (posSemidef_conjTranspose_mul_self B)

omit [DecidableEq α] in
theorem signatureBoostLower_posDef (B : Cross) : (signatureBoostLower B).PosDef := by
  have h : IsUnit (signatureBoostLower B) :=
    CFC.isUnit_sqrt_iff_isStrictlyPositive.mpr
      (posDef_one_add_conjTranspose_mul_self B).isStrictlyPositive
  exact (h.isStrictlyPositive (CFC.sqrt_nonneg _)).posDef

omit [DecidableEq α] in
theorem signatureBoostLower_mul_self (B : Cross) :
    signatureBoostLower B * signatureBoostLower B = 1 + Bᴴ * B :=
  CFC.sqrt_mul_sqrt_self _ (posDef_one_add_conjTranspose_mul_self B).posSemidef.nonneg

/-- The positive block \(1+B(1+\sqrt{1+B^*B})^{-1}B^*\). -/
def signatureBoostUpper (B : Cross) : Matrix α α ℂ :=
  1 + B * (1 + signatureBoostLower B)⁻¹ * Bᴴ

omit [DecidableEq α] in
private theorem posDef_one_add_signatureBoostLower (B : Cross) :
    (1 + signatureBoostLower B).PosDef :=
  PosDef.one.add (signatureBoostLower_posDef B)

theorem signatureBoostUpper_posDef (B : Cross) : (signatureBoostUpper B).PosDef :=
  PosDef.one.add_posSemidef
    ((posDef_one_add_signatureBoostLower B).inv.posSemidef.mul_mul_conjTranspose_same B)

theorem signatureBoostUpper_mul (B : Cross) :
    signatureBoostUpper B * B = B * signatureBoostLower B := by
  let D := signatureBoostLower B
  let R := (1 + D)⁻¹
  have hR : R * (1 + D) = 1 :=
    nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (posDef_one_add_signatureBoostLower B).isUnit)
  have hD : D * D = 1 + Bᴴ * B := signatureBoostLower_mul_self B
  have hB : Bᴴ * B = (1 + D) * (D - 1) := by
    calc
      Bᴴ * B = D * D - 1 := by rw [hD]; abel
      _ = _ := by noncomm_ring
  have hRB : R * (Bᴴ * B) = D - 1 := by rw [hB, ← Matrix.mul_assoc, hR, Matrix.one_mul]
  change (1 + B * R * Bᴴ) * B = B * D
  rw [Matrix.add_mul, Matrix.one_mul]
  calc
    B + (B * R * Bᴴ) * B = B + B * (R * (Bᴴ * B)) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hRB, Matrix.mul_sub, Matrix.mul_one]; abel

theorem signatureBoostUpper_mul_self (B : Cross) :
    signatureBoostUpper B * signatureBoostUpper B = 1 + B * Bᴴ := by
  let A := signatureBoostUpper B
  let D := signatureBoostLower B
  let R := (1 + D)⁻¹
  have hR : (1 + D) * R = 1 :=
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (posDef_one_add_signatureBoostLower B).isUnit)
  have hA : A = 1 + B * R * Bᴴ := rfl
  have hAB : A * B = B * D := signatureBoostUpper_mul B
  change A * A = _
  calc
    A * A = A + (A * B) * R * Bᴴ := by
      conv_lhs => arg 2; rw [hA]
      rw [Matrix.mul_add, Matrix.mul_one]
      simp only [Matrix.mul_assoc]
    _ = 1 + B * ((1 + D) * R) * Bᴴ := by
      rw [hAB, hA]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_assoc, add_assoc]
    _ = _ := by rw [hR, Matrix.mul_one]

/-- The Hermitian matrix with prescribed rectangular block \(B\). -/
def signatureBoostMatrix (B : Cross) : Full :=
  fromBlocks (signatureBoostUpper B) B Bᴴ (signatureBoostLower B)

theorem signatureBoostMatrix_isHermitian (B : Cross) : (signatureBoostMatrix B).IsHermitian :=
  (signatureBoostUpper_posDef B).isHermitian.fromBlocks rfl
    (signatureBoostLower_posDef B).isHermitian

theorem signatureBoostMatrix_mul_form_mul (B : Cross) :
    signatureBoostMatrix B * signatureSplitForm α β * signatureBoostMatrix B =
      signatureSplitForm α β := by
  have h := congrArg Matrix.conjTranspose (signatureBoostUpper_mul B)
  rw [conjTranspose_mul, conjTranspose_mul, (signatureBoostUpper_posDef B).isHermitian.eq,
    (signatureBoostLower_posDef B).isHermitian.eq] at h
  have h₁₁ : signatureBoostUpper B * signatureBoostUpper B + -(B * Bᴴ) = 1 := by
    rw [signatureBoostUpper_mul_self]
    abel
  have h₂₂ : Bᴴ * B + -(signatureBoostLower B * signatureBoostLower B) = -1 := by
    rw [signatureBoostLower_mul_self]
    abel
  simp only [signatureBoostMatrix, signatureSplitForm, fromBlocks_multiply, Matrix.mul_one,
    Matrix.mul_zero, Matrix.mul_neg, Matrix.neg_mul, zero_add, add_zero,
    signatureBoostUpper_mul, h, h₁₁, h₂₂, add_neg_cancel]

/-- The boost as an invertible matrix. Its inverse is obtained by conjugation
by the signature form. -/
def signatureBoostUnit (B : Cross) : Fullˣ where
  val := signatureBoostMatrix B
  inv := signatureSplitForm α β * signatureBoostMatrix B * signatureSplitForm α β
  val_inv := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, signatureBoostMatrix_mul_form_mul,
      signatureSplitForm_mul_self]
  inv_val := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (signatureBoostMatrix B),
      signatureBoostMatrix_mul_form_mul, signatureSplitForm_mul_self]

theorem signatureBoostMatrix_posDef (B : Cross) : (signatureBoostMatrix B).PosDef := by
  let A := signatureBoostUpper B
  let D := signatureBoostLower B
  have hA : A.PosDef := signatureBoostUpper_posDef B
  have hD : D.PosDef := signatureBoostLower_posDef B
  have hAdet := (isUnit_iff_isUnit_det _).mp hA.isUnit
  have hDdet := (isUnit_iff_isUnit_det _).mp hD.isUnit
  have hSchur : A - B * D⁻¹ * Bᴴ = A⁻¹ := by
    have hAB : A * B = B * D := signatureBoostUpper_mul B
    have hA2 : A * A = 1 + B * Bᴴ := signatureBoostUpper_mul_self B
    have h : A * (A - B * D⁻¹ * Bᴴ) = 1 := by
      rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hAB,
        Matrix.mul_nonsing_inv_cancel_right _ _ hDdet, hA2]
      abel
    calc
      _ = A⁻¹ * (A * (A - B * D⁻¹ * Bᴴ)) :=
        (Matrix.nonsing_inv_mul_cancel_left _ _ hAdet).symm
      _ = A⁻¹ := by rw [h, Matrix.mul_one]
  let : Invertible D := hD.isUnit.invertible
  have hNonneg : (signatureBoostMatrix B).PosSemidef := by
    change (fromBlocks A B Bᴴ D).PosSemidef
    rw [PosDef.fromBlocks₂₂ A B hD, hSchur]
    exact hA.inv.posSemidef
  exact hNonneg.posDef_iff_isUnit.mpr (signatureBoostUnit B).isUnit

end

end Langlands.Shimura
