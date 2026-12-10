import Langlands.Shimura.Unitary.SignatureBoostSmooth
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# The split-signature action in rectangular coordinates

Left multiplication followed by normalization defines the action on the
rectangular matrix space. The negative frame records the same normalization.
-/

open Matrix
open scoped ComplexOrder ContDiff MatrixOrder Matrix.Norms.L2Operator

namespace Langlands.Shimura

noncomputable section

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

local notation "Cross" => Matrix α β ℂ
local notation "Full" => Matrix (α ⊕ β) (α ⊕ β) ℂ
local notation "Neg" => Matrix β β ℂ
local notation "Frame" => Matrix (α ⊕ β) β ℂ
local notation "J" => signatureSplitForm α β

theorem signatureSplitForm_preserves_mul {g h : Full}
    (hg : gᴴ * J * g = J) (hh : hᴴ * J * h = J) :
    (g * h)ᴴ * J * (g * h) = J := by
  calc
    (g * h)ᴴ * J * (g * h) = hᴴ * (gᴴ * J * g) * h := by
      simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = J := by rw [hg, hh]

theorem isUnit_of_signatureSplitForm {g : Full} (hg : gᴴ * J * g = J) : IsUnit g := by
  have hl : (J * gᴴ * J) * g = 1 := by
    calc
      (J * gᴴ * J) * g = J * (gᴴ * J * g) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hg, signatureSplitForm_mul_self]
  apply (isUnit_iff_isUnit_det g).mpr
  have hd := congrArg Matrix.det hl
  rw [Matrix.det_mul, Matrix.det_one] at hd
  apply isUnit_iff_ne_zero.mpr
  intro h
  rw [h, mul_zero] at hd
  exact zero_ne_one hd

theorem signatureSplitForm_preserves_inv {g : Full} (hg : gᴴ * J * g = J) :
    g⁻¹ᴴ * J * g⁻¹ = J := by
  have hu := (isUnit_iff_isUnit_det g).mp (isUnit_of_signatureSplitForm hg)
  calc
    g⁻¹ᴴ * J * g⁻¹ = g⁻¹ᴴ * (gᴴ * J * g) * g⁻¹ := by rw [hg]
    _ = (g * g⁻¹)ᴴ * J * (g * g⁻¹) := by
      simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = J := by simp [mul_nonsing_inv _ hu]

theorem signatureBoostMatrix_preserves (B : Cross) :
    (signatureBoostMatrix B)ᴴ * J * signatureBoostMatrix B = J := by
  rw [(signatureBoostMatrix_isHermitian B).eq, signatureBoostMatrix_mul_form_mul]

theorem isUnit_toBlocks₂₂_of_signatureSplitForm {g : Full} (hg : gᴴ * J * g = J) :
    IsUnit g.toBlocks₂₂ := by
  obtain ⟨u, v, _, hfac⟩ := exists_signatureBoost_factor g hg
  have hd : g.toBlocks₂₂ = signatureBoostLower (signatureBoostCoordinate g) * (v : Neg) := by
    calc
      g.toBlocks₂₂ = _ := congrArg Matrix.toBlocks₂₂ hfac
      _ = _ := by simp [signatureBoostMatrix, fromBlocks_multiply]
  rw [hd]
  exact (signatureBoostLower_posDef _).isUnit.mul (Unitary.isUnit_coe (U := v))

private theorem signatureBoostCoordinate_mul_blockDiagonal_of_preserves {g : Full}
    (hg : gᴴ * J * g = J) {u : Matrix α α ℂ} {v : Neg}
    (hv : v ∈ Matrix.unitaryGroup β ℂ) :
    signatureBoostCoordinate (g * fromBlocks u 0 0 v) = signatureBoostCoordinate g := by
  obtain ⟨u₀, v₀, _, hfac⟩ := exists_signatureBoost_factor g hg
  let B := signatureBoostCoordinate g
  calc
    signatureBoostCoordinate (g * fromBlocks u 0 0 v) =
        signatureBoostCoordinate ((signatureBoostMatrix B * fromBlocks (u₀ : Matrix α α ℂ)
          0 0 (v₀ : Neg)) * fromBlocks u 0 0 v) :=
      congrArg (fun M => signatureBoostCoordinate (M * fromBlocks u 0 0 v)) hfac
    _ = signatureBoostCoordinate (signatureBoostMatrix B *
          fromBlocks ((u₀ : Matrix α α ℂ) * u) 0 0 ((v₀ : Neg) * v)) := by
      rw [Matrix.mul_assoc, fromBlocks_multiply]
      simp
    _ = B := signatureBoostCoordinate_mul_blockDiagonal B _ (mul_mem v₀.property hv)

/-- Left multiplication followed by negative-frame normalization. -/
def signatureBoostAction (g : Full) (B : Cross) : Cross :=
  signatureBoostCoordinate (g * signatureBoostMatrix B)

theorem signatureBoostAction_one (B : Cross) : signatureBoostAction 1 B = B := by
  simpa only [signatureBoostAction, Matrix.one_mul, fromBlocks_one, Matrix.mul_one] using
    signatureBoostCoordinate_mul_blockDiagonal B (1 : Matrix α α ℂ)
      (v := 1) (one_mem (Matrix.unitaryGroup β ℂ))

theorem signatureBoostAction_mul {g h : Full} (hg : gᴴ * J * g = J) (hh : hᴴ * J * h = J)
    (B : Cross) :
    signatureBoostAction (g * h) B = signatureBoostAction g (signatureBoostAction h B) := by
  have hhP := signatureSplitForm_preserves_mul hh (signatureBoostMatrix_preserves B)
  obtain ⟨u, v, _, hfac⟩ := exists_signatureBoost_factor (h * signatureBoostMatrix B) hhP
  let Q := signatureBoostMatrix (signatureBoostAction h B)
  have hQ : Qᴴ * J * Q = J := signatureBoostMatrix_preserves _
  change signatureBoostCoordinate ((g * h) * signatureBoostMatrix B) =
    signatureBoostCoordinate (g * Q)
  rw [Matrix.mul_assoc, hfac, ← Matrix.mul_assoc]
  exact signatureBoostCoordinate_mul_blockDiagonal_of_preserves
    (signatureSplitForm_preserves_mul hg hQ) v.property

theorem signatureBoostAction_inv_apply {g : Full} (hg : gᴴ * J * g = J) (B : Cross) :
    signatureBoostAction g⁻¹ (signatureBoostAction g B) = B := by
  rw [← signatureBoostAction_mul (signatureSplitForm_preserves_inv hg) hg,
    nonsing_inv_mul _ ((isUnit_iff_isUnit_det g).mp (isUnit_of_signatureSplitForm hg)),
    signatureBoostAction_one]

theorem contDiff_signatureBoostAction {g : Full} (hg : gᴴ * J * g = J) :
    ContDiff ℝ ∞ (signatureBoostAction g) := by
  let F : Cross → Full := fun B => g * signatureBoostMatrix B
  have hF : ContDiff ℝ ∞ F :=
    contDiff_matrixMul.comp (contDiff_const.prodMk contDiff_signatureBoostMatrix)
  rw [contDiff_iff_contDiffAt]
  intro B
  have hd := isUnit_toBlocks₂₂_of_signatureSplitForm
    (signatureSplitForm_preserves_mul hg (signatureBoostMatrix_preserves B))
  change ContDiffAt ℝ ∞ (fun C => signatureBoostCoordinate (F C)) B
  exact (contDiffAt_signatureBoostCoordinate hd).fun_comp B hF.contDiffAt

/-- The negative columns of the Hermitian representative. -/
def signatureBoostFrame (B : Cross) : Frame :=
  fromRows B (signatureBoostLower B)

theorem signatureFrameGram_fromRows (U V : Cross) (S T : Neg) :
    (fromRows U S)ᴴ * J * fromRows V T = Uᴴ * V - Sᴴ * T := by
  rw [Matrix.mul_assoc, signatureSplitForm, fromBlocks_mul_fromRows]
  simp only [Matrix.one_mul, Matrix.zero_mul, add_zero, zero_add, Matrix.neg_mul,
    conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows,
    Matrix.mul_neg, sub_eq_add_neg]

theorem signatureBoostFrame_gram (B : Cross) :
    (signatureBoostFrame B)ᴴ * J * signatureBoostFrame B = -1 := by
  rw [signatureBoostFrame, signatureFrameGram_fromRows,
    (signatureBoostLower_posDef B).isHermitian.eq, signatureBoostLower_mul_self]
  abel

/-- The negative columns after left multiplication have the new normalized
frame times the left-polar unitary. -/
theorem signatureBoostAction_frame {g : Full} (hg : gᴴ * J * g = J) (B : Cross) :
    g * signatureBoostFrame B = signatureBoostFrame (signatureBoostAction g B) *
      signatureFrameUnitary (g * signatureBoostMatrix B).toBlocks₂₂ := by
  let F := g * signatureBoostMatrix B
  have hF := signatureSplitForm_preserves_mul hg (signatureBoostMatrix_preserves B)
  obtain ⟨u, v, hv, hfac⟩ := exists_signatureBoost_factor F hF
  have hcol : g * signatureBoostFrame B = F.toCols₂ := by
    ext i j
    simp only [mul_apply, signatureBoostFrame, F, toCols₂_apply, signatureBoostMatrix]
    apply Finset.sum_congr rfl
    rintro (k | k) _
    all_goals rfl
  rw [hcol, ← show (v : Neg) = signatureFrameUnitary (g * signatureBoostMatrix B).toBlocks₂₂
    from hv]
  calc
    F.toCols₂ = (signatureBoostMatrix (signatureBoostCoordinate F) *
        fromBlocks (u : Matrix α α ℂ) 0 0 (v : Neg)).toCols₂ :=
      congrArg Matrix.toCols₂ hfac
    _ = _ := by
      rw [signatureBoostMatrix, fromBlocks_multiply, ← fromCols_fromRows_eq_fromBlocks,
        toCols₂_fromCols]
      simp only [signatureBoostAction, F, signatureBoostFrame, fromRows_mul, Matrix.mul_zero,
        zero_add]

end

end Langlands.Shimura
