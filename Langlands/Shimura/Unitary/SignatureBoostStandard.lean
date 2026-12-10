import Langlands.Shimura.Unitary.SignatureBoostTrivialization
import Langlands.Shimura.Unitary.SignatureCentralizerTraceForm
import Mathlib.Topology.Algebra.Group.Units

/-!
# Boost coordinates for the standard signature form

Indexing the positive and negative positions separately identifies
the split-form group of units with the group on `Fin n`.
-/

open Matrix

namespace Langlands.Shimura

noncomputable section

set_option autoImplicit false

variable {n r : ℕ}

local notation "Pos" => Fin (min n r)
local notation "Neg" => Fin (n - min n r)
local notation "Full" => Matrix (Pos ⊕ Neg) (Pos ⊕ Neg) ℂ
local notation "Std" => Matrix (Fin n) (Fin n) ℂ

/-- Enumerate the positive positions first, followed by the negative positions. -/
def signatureSplitFinEquiv (n r : ℕ) :
    Fin (min n r) ⊕ Fin (n - min n r) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le (Nat.min_le_left n r)))

theorem signatureSplitFinEquiv_inl_lt (i : Pos) :
    (signatureSplitFinEquiv n r (Sum.inl i)).val < r :=
  i.isLt.trans_le (Nat.min_le_right n r)

theorem signatureSplitFinEquiv_inr_ge (j : Neg) :
    r ≤ (signatureSplitFinEquiv n r (Sum.inr j)).val := by
  have hj : min n r + j.val < n := (signatureSplitFinEquiv n r (Sum.inr j)).isLt
  change r ≤ min n r + j.val
  omega

local notation "e" => signatureSplitFinEquiv n r
local notation "E" => Matrix.reindexAlgEquiv ℂ ℂ e

@[simp]
theorem reindex_signatureSplitForm :
    E (signatureSplitForm Pos Neg) = signatureMatrix n r := by
  ext i j
  obtain ⟨i, rfl⟩ := (e).surjective i
  obtain ⟨j, rfl⟩ := (e).surjective j
  change signatureSplitForm Pos Neg ((e).symm (e i)) ((e).symm (e j)) = _
  simp only [Equiv.symm_apply_apply]
  cases i with
  | inl i =>
    have hi := signatureSplitFinEquiv_inl_lt (n := n) (r := r) i
    cases j <;> simp [signatureSplitForm, signatureMatrix, Matrix.diagonal_apply,
      Matrix.one_apply, hi, (e).injective.eq_iff]
  | inr i =>
    have hi := not_lt.mpr (signatureSplitFinEquiv_inr_ge (n := n) (r := r) i)
    cases j <;> simp [signatureSplitForm, signatureMatrix, Matrix.diagonal_apply,
      Matrix.one_apply, hi, (e).injective.eq_iff, apply_ite]

private theorem mem_signatureUnitary_iff_gram (g : Stdˣ) :
    g ∈ signatureUnitary n r ↔ (g : Std)ᴴ * signatureMatrix n r * (g : Std) =
      signatureMatrix n r := by
  rw [signatureUnitary, AlgebraInvolution.mem_unitary_iff, signatureAdjoint_eq]
  let J := signatureMatrix n r
  change (g : Std) * (J * (g : Std)ᴴ * J) = 1 ↔ (g : Std)ᴴ * J * (g : Std) = J
  rw [mul_eq_one_comm]
  constructor
  · intro h
    calc
      _ = J * ((J * (g : Std)ᴴ * J) * (g : Std)) := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
          signatureMatrix_sq, Matrix.one_mul]
      _ = J := by rw [h, Matrix.mul_one]
  · intro h
    calc
      _ = J * ((g : Std)ᴴ * J * (g : Std)) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h, signatureMatrix_sq]

private def signatureSplitUnitsEquiv :
    Fullˣ ≃ₜ* Stdˣ :=
  Units.mapContinuousMulEquiv
    { (E).toMulEquiv with
      continuous_toFun := continuous_id.matrix_reindex e e
      continuous_invFun := continuous_id.matrix_reindex (e).symm (e).symm }

private theorem mem_signatureSplitUnitsEquiv_iff (g : Fullˣ) :
    signatureSplitUnitsEquiv g ∈ signatureUnitary n r ↔
      g ∈ signatureSplitUnitary Pos Neg := by
  rw [mem_signatureUnitary_iff_gram]
  change (E (g : Full))ᴴ * signatureMatrix n r * E (g : Full) = signatureMatrix n r ↔
    (g : Full)ᴴ * signatureSplitForm Pos Neg * (g : Full) = signatureSplitForm Pos Neg
  rw [← reindex_signatureSplitForm, show (E (g : Full))ᴴ = E ((g : Full)ᴴ) from rfl,
    ← map_mul, ← map_mul]
  exact (E).injective.eq_iff

/-- Regrouping the indices gives an isomorphism of topological groups. -/
def signatureSplitUnitaryEquiv : signatureSplitUnitary Pos Neg ≃ₜ* signatureUnitary n r where
  toFun g := ⟨signatureSplitUnitsEquiv g.val, (mem_signatureSplitUnitsEquiv_iff g.val).mpr g.2⟩
  invFun g := ⟨signatureSplitUnitsEquiv.symm g.val,
    (mem_signatureSplitUnitsEquiv_iff _).mp (by
      rw [ContinuousMulEquiv.apply_symm_apply]
      exact g.property)⟩
  left_inv g := Subtype.ext (signatureSplitUnitsEquiv.symm_apply_apply g.val)
  right_inv g := Subtype.ext (signatureSplitUnitsEquiv.apply_symm_apply g.val)
  map_mul' g h := Subtype.ext (map_mul signatureSplitUnitsEquiv g.val h.val)
  continuous_toFun := (signatureSplitUnitsEquiv.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (signatureSplitUnitsEquiv.symm.continuous.comp continuous_subtype_val).subtype_mk _

@[simp]
theorem signatureSplitUnitaryEquiv_matrix (g : signatureSplitUnitary Pos Neg) :
    (↑(signatureSplitUnitaryEquiv (n := n) (r := r) g).val : Std) =
      E (signatureSplitUnitaryMatrix g) := rfl

/-- Rectangular block and compact coordinates on the standard signature unitary group. -/
def signatureBoostStandardTrivialization :
    Matrix Pos Neg ℂ × (unitaryGroup Pos ℂ × unitaryGroup Neg ℂ) ≃ₜ signatureUnitary n r :=
  signatureBoostTrivialization.trans (signatureSplitUnitaryEquiv (n := n) (r := r)).toHomeomorph

@[simp]
theorem signatureBoostStandardTrivialization_matrix (B : Matrix Pos Neg ℂ)
    (k : unitaryGroup Pos ℂ × unitaryGroup Neg ℂ) :
    (↑(signatureBoostStandardTrivialization (n := n) (r := r) (B, k)).val : Std) =
      E (signatureBoostMatrix B *
        fromBlocks (k.1 : Matrix Pos Pos ℂ) 0 0 (k.2 : Matrix Neg Neg ℂ)) := rfl

end

end Langlands.Shimura
