import Langlands.Shimura.Unitary.SignatureBoost
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Negative-frame factorization in split signature

The left polar unitary of the lower-right block normalizes the negative
frame. The Hermitian representative with this normalized frame gives a
factorization with a block-diagonal unitary right factor.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace Langlands.Shimura

noncomputable section

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

local notation "Cross" => Matrix α β ℂ
local notation "Full" => Matrix (α ⊕ β) (α ⊕ β) ℂ

/-- The left polar unitary of an invertible negative block. -/
def signatureFrameUnitary (d : Matrix β β ℂ) : Matrix β β ℂ :=
  (CFC.sqrt (d * dᴴ))⁻¹ * d

omit [Fintype α] [DecidableEq α] in
private theorem signatureFrameRoot_posDef {d : Matrix β β ℂ} (hd : IsUnit d) :
    (CFC.sqrt (d * dᴴ)).PosDef := by
  have h := (hd.mul ((isUnit_conjTranspose d).mpr hd)).isStrictlyPositive
    (posSemidef_self_mul_conjTranspose d).nonneg
  exact (h.sqrt _).posDef

omit [Fintype α] [DecidableEq α] in
theorem signatureFrameUnitary_mem {d : Matrix β β ℂ} (hd : IsUnit d) :
    signatureFrameUnitary d ∈ Matrix.unitaryGroup β ℂ := by
  let D := CFC.sqrt (d * dᴴ)
  have hD := signatureFrameRoot_posDef hd
  have hDdet := (isUnit_iff_isUnit_det _).mp hD.isUnit
  have hDsq : D * D = d * dᴴ :=
    CFC.sqrt_mul_sqrt_self _ (posSemidef_self_mul_conjTranspose d).nonneg
  rw [Matrix.mem_unitaryGroup_iff]
  change (D⁻¹ * d) * (D⁻¹ * d)ᴴ = 1
  rw [conjTranspose_mul, conjTranspose_nonsing_inv, hD.isHermitian.eq]
  calc
    (D⁻¹ * d) * (dᴴ * D⁻¹) = D⁻¹ * (d * dᴴ) * D⁻¹ := by
      simp only [Matrix.mul_assoc]
    _ = 1 := by rw [← hDsq, ← Matrix.mul_assoc D⁻¹, nonsing_inv_mul _ hDdet,
      Matrix.one_mul, mul_nonsing_inv _ hDdet]

/-- The upper-right block of the normalized negative frame. -/
def signatureBoostCoordinate (g : Full) : Cross :=
  g.toBlocks₁₂ * (signatureFrameUnitary g.toBlocks₂₂)ᴴ

omit [DecidableEq α] in
/-- Normalization of a negative frame with signature Gram matrix \(-1\). -/
theorem signatureNegativeFrame_factor {b : Cross} {d : Matrix β β ℂ}
    (hd : dᴴ * d = 1 + bᴴ * b) :
    let v := signatureFrameUnitary d
    let B := b * vᴴ
    v ∈ Matrix.unitaryGroup β ℂ ∧ B * v = b ∧ signatureBoostLower B * v = d := by
  let D := CFC.sqrt (d * dᴴ)
  let v := signatureFrameUnitary d
  let B := b * vᴴ
  have hdunit : IsUnit d := isUnit_of_mul_isUnit_right
    (hd ▸ (PosDef.one.add_posSemidef (posSemidef_conjTranspose_mul_self b)).isUnit :
      IsUnit (dᴴ * d))
  have hv : v ∈ Matrix.unitaryGroup β ℂ := signatureFrameUnitary_mem hdunit
  have hvleft : vᴴ * v = 1 := Matrix.mem_unitaryGroup_iff'.mp hv
  have hvright : v * vᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hv
  have hD := signatureFrameRoot_posDef hdunit
  have hb : B * v = b := by
    simp only [B, Matrix.mul_assoc, hvleft, Matrix.mul_one]
  have hDv : D * v = d := by
    change D * (D⁻¹ * d) = d
    rw [← Matrix.mul_assoc, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hD.isUnit),
      Matrix.one_mul]
  have hDB : D * D = 1 + Bᴴ * B := by
    have h := congrArg (fun M => v * M * vᴴ) hd
    rw [← hDv, ← hb, conjTranspose_mul, conjTranspose_mul, hD.isHermitian.eq] at h
    calc
      D * D = v * ((vᴴ * D) * (D * v)) * vᴴ := by
        simp only [← Matrix.mul_assoc, hvright, Matrix.one_mul]
        rw [Matrix.mul_assoc (D * D) v, hvright, Matrix.mul_one]
      _ = v * (1 + (vᴴ * Bᴴ) * (B * v)) * vᴴ := h
      _ = 1 + Bᴴ * B := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hvright,
          ← Matrix.mul_assoc, Matrix.one_mul]
        rw [Matrix.mul_assoc (Bᴴ * B) v, hvright, Matrix.mul_one]
  have hroot : signatureBoostLower B = D :=
    CFC.sqrt_unique hDB hD.posSemidef.nonneg
  exact ⟨hv, hb, hroot ▸ hDv⟩

omit [DecidableEq α] in
theorem signatureFrameUnitary_signatureBoostLower_mul (B : Cross) {v : Matrix β β ℂ}
    (hv : v ∈ Matrix.unitaryGroup β ℂ) :
    signatureFrameUnitary (signatureBoostLower B * v) = v := by
  let D := signatureBoostLower B
  have hD : D.PosDef := signatureBoostLower_posDef B
  have hvright : v * vᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hv
  have hGram : (D * v) * (D * v)ᴴ = D * D := by
    rw [conjTranspose_mul, hD.isHermitian.eq, ← Matrix.mul_assoc,
      Matrix.mul_assoc D, hvright, Matrix.mul_one]
  change (CFC.sqrt ((D * v) * (D * v)ᴴ))⁻¹ * (D * v) = v
  rw [hGram, CFC.sqrt_mul_self D hD.posSemidef.nonneg, ← Matrix.mul_assoc,
    nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hD.isUnit), Matrix.one_mul]

/-- The compact factor and the boost coordinate give a product decomposition
of each matrix that preserves the split signature form. -/
theorem exists_signatureBoost_factor (g : Full)
    (hg : gᴴ * signatureSplitForm α β * g = signatureSplitForm α β) :
    ∃ (u : Matrix.unitaryGroup α ℂ) (v : Matrix.unitaryGroup β ℂ),
      (v : Matrix β β ℂ) = signatureFrameUnitary g.toBlocks₂₂ ∧
      g = signatureBoostMatrix (signatureBoostCoordinate g) *
        fromBlocks (u : Matrix α α ℂ) 0 0 (v : Matrix β β ℂ) := by
  let J := signatureSplitForm α β
  let b := g.toBlocks₁₂
  let d := g.toBlocks₂₂
  let v := signatureFrameUnitary d
  let B := signatureBoostCoordinate g
  let P := signatureBoostMatrix B
  let Q : Full := (↑((signatureBoostUnit B)⁻¹))
  have hg₂₂ := hg
  conv_lhs at hg₂₂ => rw [← fromBlocks_toBlocks g]
  simp only [signatureSplitForm, fromBlocks_conjTranspose, fromBlocks_multiply,
    Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_zero, add_zero,
    zero_add, fromBlocks_inj] at hg₂₂
  have hGram : dᴴ * d = 1 + bᴴ * b := by
    have h : bᴴ * b + -(dᴴ * d) = -1 := hg₂₂.2.2.2
    calc
      dᴴ * d = bᴴ * b - (bᴴ * b + -(dᴴ * d)) := by abel
      _ = 1 + bᴴ * b := by rw [h]; abel
  obtain ⟨hv, hb, hd⟩ : v ∈ Matrix.unitaryGroup β ℂ ∧
      B * v = b ∧ signatureBoostLower B * v = d :=
    signatureNegativeFrame_factor hGram
  have hvright : v * vᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hv
  have hJ : Jᴴ = J := by simp [J, signatureSplitForm, fromBlocks_conjTranspose]
  have hJJ : J * J = 1 := signatureSplitForm_mul_self
  have hP : Pᴴ = P := (signatureBoostMatrix_isHermitian B).eq
  have hPform : P * J * P = J := signatureBoostMatrix_mul_form_mul B
  have hQ : Q = J * P * J := rfl
  have hQstar : Qᴴ = Q := by
    rw [hQ, conjTranspose_mul, conjTranspose_mul, hJ, hP, Matrix.mul_assoc]
  have hQform : Qᴴ * J * Q = J := by
    rw [hQstar, show Q * J = J * P by rw [hQ, Matrix.mul_assoc (J * P), hJJ, Matrix.mul_one],
      hQ]
    calc
      (J * P) * (J * P * J) = J * (P * J * P) * J := by simp only [Matrix.mul_assoc]
      _ = J := by rw [hPform, hJJ, Matrix.one_mul]
  have hQblocks : Q = fromBlocks (signatureBoostUpper B) (-B) (-Bᴴ) (signatureBoostLower B) := by
    simp [hQ, J, P, signatureSplitForm, signatureBoostMatrix, fromBlocks_multiply]
  let k := Q * g
  have hkform : kᴴ * J * k = J := by
    calc
      kᴴ * J * k = gᴴ * (Qᴴ * J * Q) * g := by
        simp only [k, conjTranspose_mul, Matrix.mul_assoc]
      _ = J := by rw [hQform, hg]
  have hkBlocks : k = fromBlocks
      (signatureBoostUpper B * g.toBlocks₁₁ + (-B) * g.toBlocks₂₁)
      (signatureBoostUpper B * b + (-B) * d)
      ((-Bᴴ) * g.toBlocks₁₁ + signatureBoostLower B * g.toBlocks₂₁)
      ((-Bᴴ) * b + signatureBoostLower B * d) := by
    conv_lhs => rw [show k = Q * g by rfl, hQblocks, ← fromBlocks_toBlocks g]
    rw [fromBlocks_multiply]
  have hk12 : k.toBlocks₁₂ = 0 := by
    have h := congrArg Matrix.toBlocks₁₂ hkBlocks
    rw [toBlocks_fromBlocks₁₂] at h
    rw [h, ← hb, ← hd, Matrix.neg_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      signatureBoostUpper_mul, add_neg_cancel]
  have hk22 : k.toBlocks₂₂ = v := by
    have h := congrArg Matrix.toBlocks₂₂ hkBlocks
    rw [toBlocks_fromBlocks₂₂] at h
    rw [h, ← hb, ← hd, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.add_mul,
      Matrix.neg_mul, signatureBoostLower_mul_self]
    rw [show -(Bᴴ * B) + (1 + Bᴴ * B) = 1 by abel, Matrix.one_mul]
  have hk' : k = fromBlocks k.toBlocks₁₁ 0 k.toBlocks₂₁ v := by
    conv_lhs => rw [← fromBlocks_toBlocks k, hk12, hk22]
  let w := k.toBlocks₂₁
  let u := k.toBlocks₁₁
  have hkEq := hkform
  rw [hk'] at hkEq
  simp only [J, signatureSplitForm, fromBlocks_conjTranspose, fromBlocks_multiply,
    conjTranspose_zero, Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul,
    Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero, fromBlocks_inj] at hkEq
  have hwstar : wᴴ * v = 0 := by
    have h : -(wᴴ * v) = 0 := hkEq.2.1
    exact neg_eq_zero.mp h
  have hw : w = 0 := by
    have h : wᴴ = 0 := by
      calc
        wᴴ = (wᴴ * v) * vᴴ := by rw [Matrix.mul_assoc, hvright, Matrix.mul_one]
        _ = 0 := by rw [hwstar, Matrix.zero_mul]
    simpa only [conjTranspose_conjTranspose, conjTranspose_zero] using
      congrArg Matrix.conjTranspose h
  have hu : u ∈ Matrix.unitaryGroup α ℂ := by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    change uᴴ * u = 1
    have h : uᴴ * u + -(wᴴ * w) = 1 := hkEq.1
    simpa only [hw, Matrix.mul_zero, neg_zero, add_zero] using h
  refine ⟨⟨u, hu⟩, ⟨v, hv⟩, rfl, ?_⟩
  change g = P * fromBlocks u 0 0 v
  have hPQ : P * Q = 1 := (signatureBoostUnit B).val_inv
  calc
    g = P * k := by rw [show k = Q * g by rfl, ← Matrix.mul_assoc, hPQ, Matrix.one_mul]
    _ = _ := congrArg (P * ·) (hk'.trans (by rw [show k.toBlocks₂₁ = 0 from hw]))

theorem signatureBoostCoordinate_mul_blockDiagonal (B : Cross) (u : Matrix α α ℂ)
    {v : Matrix β β ℂ} (hv : v ∈ Matrix.unitaryGroup β ℂ) :
    signatureBoostCoordinate (signatureBoostMatrix B * fromBlocks u 0 0 v) = B := by
  have hvright : v * vᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hv
  simp only [signatureBoostCoordinate, signatureBoostMatrix, fromBlocks_multiply,
    Matrix.mul_zero, zero_add, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₂,
    signatureFrameUnitary_signatureBoostLower_mul B hv, Matrix.mul_assoc, hvright,
    Matrix.mul_one]

theorem signatureBoostMatrix_mul_blockDiagonal_preserves (B : Cross)
    {u : Matrix α α ℂ} {v : Matrix β β ℂ}
    (hu : u ∈ Matrix.unitaryGroup α ℂ) (hv : v ∈ Matrix.unitaryGroup β ℂ) :
    let g := signatureBoostMatrix B * fromBlocks u 0 0 v
    gᴴ * signatureSplitForm α β * g = signatureSplitForm α β := by
  let J := signatureSplitForm α β
  let P := signatureBoostMatrix B
  let K := fromBlocks u 0 0 v
  have hu' : uᴴ * u = 1 := Matrix.mem_unitaryGroup_iff'.mp hu
  have hv' : vᴴ * v = 1 := Matrix.mem_unitaryGroup_iff'.mp hv
  have hK : Kᴴ * J * K = J := by
    simp only [K, J, signatureSplitForm, fromBlocks_conjTranspose, fromBlocks_multiply,
      conjTranspose_zero, Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_zero,
      Matrix.zero_mul, zero_add, add_zero, neg_zero, hu', hv']
  change (P * K)ᴴ * J * (P * K) = J
  calc
    (P * K)ᴴ * J * (P * K) = Kᴴ * (P * J * P) * K := by
      simp only [conjTranspose_mul, (signatureBoostMatrix_isHermitian B).eq, P,
        Matrix.mul_assoc]
    _ = J := by rw [signatureBoostMatrix_mul_form_mul, hK]

end

end Langlands.Shimura
