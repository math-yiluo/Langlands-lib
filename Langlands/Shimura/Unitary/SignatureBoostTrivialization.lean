import Langlands.Shimura.Unitary.SignatureBoostAction
import Mathlib.Topology.Algebra.Star.Unitary

/-!
# Rectangular coordinates and the compact factors

The split-signature unitary group is homeomorphic to the space of rectangular
complex matrices times the two ordinary unitary groups.
-/

open Matrix
open scoped ContDiff Matrix.Norms.L2Operator

namespace Langlands.Shimura

noncomputable section

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

local notation "Full" => Matrix (α ⊕ β) (α ⊕ β) ℂ
local notation "Cross" => Matrix α β ℂ
local notation "J" => signatureSplitForm α β
local notation "K" => Matrix.unitaryGroup α ℂ × Matrix.unitaryGroup β ℂ

/-- Invertible matrices preserving the split Hermitian form. -/
def signatureSplitUnitary (α β : Type*) [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] : Subgroup (Matrix (α ⊕ β) (α ⊕ β) ℂ)ˣ where
  carrier := {g | (g : Matrix (α ⊕ β) (α ⊕ β) ℂ)ᴴ * signatureSplitForm α β * g =
    signatureSplitForm α β}
  one_mem' := by simp
  mul_mem' hg hh := signatureSplitForm_preserves_mul hg hh
  inv_mem' {g} hg := by
    change (↑g⁻¹ : Matrix (α ⊕ β) (α ⊕ β) ℂ)ᴴ * signatureSplitForm α β *
      (↑g⁻¹ : Matrix (α ⊕ β) (α ⊕ β) ℂ) = signatureSplitForm α β
    rw [Matrix.coe_units_inv]
    exact signatureSplitForm_preserves_inv hg

local notation "G" => signatureSplitUnitary α β

/-- The underlying matrix of an element of the split-signature unitary group. -/
def signatureSplitUnitaryMatrix (g : G) : Full := ↑g.val

theorem signatureSplitUnitaryMatrix_preserves (g : G) :
    (signatureSplitUnitaryMatrix g)ᴴ * J * signatureSplitUnitaryMatrix g = J :=
  g.property

theorem continuous_signatureSplitUnitaryMatrix :
    Continuous (signatureSplitUnitaryMatrix : G → Full) :=
  Units.continuous_val.comp continuous_subtype_val

/-- The boost section in the group of matrix units. -/
def signatureBoostSection (B : Cross) : G :=
  ⟨signatureBoostUnit B, signatureBoostMatrix_preserves B⟩

@[simp]
theorem signatureSplitUnitaryMatrix_signatureBoostSection (B : Cross) :
    signatureSplitUnitaryMatrix (signatureBoostSection B) = signatureBoostMatrix B := rfl

theorem continuous_signatureBoostSection : Continuous (signatureBoostSection : Cross → G) := by
  have hP := (contDiff_signatureBoostMatrix (α := α) (β := β)).continuous
  have hQ : Continuous (fun B : Cross => (↑((signatureBoostUnit B)⁻¹) : Full)) :=
    (continuous_const.mul hP).mul continuous_const
  have h : Continuous (signatureBoostUnit : Cross → Fullˣ) :=
    Units.continuous_iff.mpr ⟨hP, hQ⟩
  exact h.subtype_mk _

private def blockDiagonalMatrix : K →* Full where
  toFun k := fromBlocks (k.1 : Matrix α α ℂ) 0 0 (k.2 : Matrix β β ℂ)
  map_one' := fromBlocks_one
  map_mul' k l := by
    change fromBlocks ((k.1 : Matrix α α ℂ) * (l.1 : Matrix α α ℂ)) 0 0
      ((k.2 : Matrix β β ℂ) * (l.2 : Matrix β β ℂ)) =
      fromBlocks (k.1 : Matrix α α ℂ) 0 0 (k.2 : Matrix β β ℂ) *
        fromBlocks (l.1 : Matrix α α ℂ) 0 0 (l.2 : Matrix β β ℂ)
    rw [fromBlocks_multiply]
    simp

@[simp]
theorem signatureBoostMatrix_zero : signatureBoostMatrix (0 : Cross) = 1 := by
  simp [signatureBoostMatrix, signatureBoostUpper, signatureBoostLower, fromBlocks_one]

/-- The two unitary factors act by block diagonal matrices. -/
def signatureBlockDiagonal : K →* G :=
  blockDiagonalMatrix.toHomUnits.codRestrict G fun k => by
    have h := signatureBoostMatrix_mul_blockDiagonal_preserves (0 : Cross)
      k.1.property k.2.property
    change (blockDiagonalMatrix k)ᴴ * J * blockDiagonalMatrix k = J
    simpa [blockDiagonalMatrix] using h

@[simp]
theorem signatureSplitUnitaryMatrix_signatureBlockDiagonal (k : K) :
    signatureSplitUnitaryMatrix (signatureBlockDiagonal k) =
      fromBlocks (k.1 : Matrix α α ℂ) 0 0 (k.2 : Matrix β β ℂ) := rfl

theorem continuous_signatureBlockDiagonal : Continuous (signatureBlockDiagonal : K → G) := by
  have hK : Continuous (blockDiagonalMatrix : K → Full) := by
    apply continuous_matrix
    intro i j
    cases i <;> cases j
    · exact (continuous_subtype_val.comp continuous_fst).matrix_elem _ _
    · exact continuous_const
    · exact continuous_const
    · exact (continuous_subtype_val.comp continuous_snd).matrix_elem _ _
  have h : Continuous (blockDiagonalMatrix.toHomUnits : K → Fullˣ) :=
    Units.continuous_iff.mpr ⟨hK, hK.comp continuous_inv⟩
  exact h.subtype_mk _

/-- The rectangular coordinate of a split-signature unitary matrix. -/
def signatureBoostGroupCoordinate (g : G) : Cross :=
  signatureBoostCoordinate (signatureSplitUnitaryMatrix g)

theorem continuous_signatureBoostGroupCoordinate :
    Continuous (signatureBoostGroupCoordinate : G → Cross) := by
  rw [continuous_iff_continuousAt]
  intro g
  have hd := isUnit_toBlocks₂₂_of_signatureSplitForm (signatureSplitUnitaryMatrix_preserves g)
  exact (contDiffAt_signatureBoostCoordinate hd).continuousAt.comp
    continuous_signatureSplitUnitaryMatrix.continuousAt

private def boostResidual (g : G) : Full :=
  (↑((signatureBoostUnit (signatureBoostGroupCoordinate g))⁻¹) : Full) *
    signatureSplitUnitaryMatrix g

private theorem boostResidual_eq {g : G} {k : K}
    (h : signatureSplitUnitaryMatrix g =
      signatureBoostMatrix (signatureBoostGroupCoordinate g) * blockDiagonalMatrix k) :
    boostResidual g = blockDiagonalMatrix k := by
  let P := signatureBoostUnit (signatureBoostGroupCoordinate g)
  change (↑P⁻¹ : Full) * signatureSplitUnitaryMatrix g = blockDiagonalMatrix k
  calc
    _ = (↑P⁻¹ : Full) * ((P : Full) * blockDiagonalMatrix k) := congrArg (↑P⁻¹ * ·) h
    _ = _ := by rw [← Matrix.mul_assoc, Units.inv_mul P, Matrix.one_mul]

private theorem boostResidual_mem (g : G) :
    (boostResidual g).toBlocks₁₁ ∈ Matrix.unitaryGroup α ℂ ∧
      (boostResidual g).toBlocks₂₂ ∈ Matrix.unitaryGroup β ℂ := by
  obtain ⟨u, v, _, h⟩ := exists_signatureBoost_factor _
    (signatureSplitUnitaryMatrix_preserves g)
  rw [boostResidual_eq (k := (u, v)) h]
  exact ⟨u.property, v.property⟩

private def boostCompactCoordinate (g : G) : K :=
  (⟨(boostResidual g).toBlocks₁₁, (boostResidual_mem g).1⟩,
    ⟨(boostResidual g).toBlocks₂₂, (boostResidual_mem g).2⟩)

private theorem boostCompactCoordinate_eq {g : G} {k : K}
    (h : signatureSplitUnitaryMatrix g =
      signatureBoostMatrix (signatureBoostGroupCoordinate g) * blockDiagonalMatrix k) :
    boostCompactCoordinate g = k := by
  have hr := boostResidual_eq h
  exact Prod.ext (Subtype.ext (congrArg Matrix.toBlocks₁₁ hr))
    (Subtype.ext (congrArg Matrix.toBlocks₂₂ hr))

/-- The boost followed by a block unitary gives global product coordinates. -/
def signatureBoostTrivialization : Cross × K ≃ₜ G where
  toFun p := signatureBoostSection p.1 * signatureBlockDiagonal p.2
  invFun g := (signatureBoostGroupCoordinate g, boostCompactCoordinate g)
  left_inv := by
    rintro ⟨B, k⟩
    let g : G := signatureBoostSection B * signatureBlockDiagonal k
    have hz : signatureBoostGroupCoordinate g = B :=
      signatureBoostCoordinate_mul_blockDiagonal B _ k.2.property
    refine Prod.ext hz (boostCompactCoordinate_eq ?_)
    rw [hz]
    rfl
  right_inv := by
    intro g
    obtain ⟨u, v, _, h⟩ := exists_signatureBoost_factor _
      (signatureSplitUnitaryMatrix_preserves g)
    dsimp only
    rw [boostCompactCoordinate_eq (k := (u, v)) h]
    exact Subtype.ext (Units.ext h.symm)
  continuous_toFun := (continuous_signatureBoostSection.comp continuous_fst).mul
    (continuous_signatureBlockDiagonal.comp continuous_snd)
  continuous_invFun := by
    have h := continuous_signatureBoostGroupCoordinate (α := α) (β := β)
    have hP : Continuous (signatureBoostUnit : Cross → Fullˣ) :=
      continuous_subtype_val.comp continuous_signatureBoostSection
    have hr : Continuous (boostResidual : G → Full) :=
      (Units.continuous_coe_inv.comp (hP.comp h)).mul continuous_signatureSplitUnitaryMatrix
    have hu : Continuous (Matrix.toBlocks₁₁ : Full → Matrix α α ℂ) :=
      (matrixSubmatrixCLM Sum.inl Sum.inl).continuous
    have hv : Continuous (Matrix.toBlocks₂₂ : Full → Matrix β β ℂ) :=
      (matrixSubmatrixCLM Sum.inr Sum.inr).continuous
    exact h.prodMk (((hu.comp hr).subtype_mk _).prodMk ((hv.comp hr).subtype_mk _))

@[simp]
theorem signatureBoostTrivialization_apply (B : Cross) (k : K) :
    signatureBoostTrivialization (B, k) = signatureBoostSection B * signatureBlockDiagonal k :=
  rfl

theorem signatureBoostTrivialization_symm_fst (g : G) :
    (signatureBoostTrivialization.symm g).1 = signatureBoostGroupCoordinate g := rfl

end

end Langlands.Shimura
