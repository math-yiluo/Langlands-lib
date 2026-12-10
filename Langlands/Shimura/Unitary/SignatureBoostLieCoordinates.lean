import Langlands.Shimura.Unitary.SignatureBoostStandard
import Langlands.Shimura.Unitary.SignatureBoostTangent
import Langlands.Shimura.Unitary.SignatureProductTraceForm

/-!
# Lie algebra coordinates for a standard signature boost

Regroup the standard signature indices into a positive and a negative block.
A skew direction for the signature adjoint then has two skew-Hermitian
diagonal blocks and one free complex rectangular block.
-/

open Matrix

namespace Langlands.Shimura

noncomputable section

set_option autoImplicit false

variable {n r : ℕ}

local notation "Pos" => Fin (min n r)
local notation "Neg" => Fin (n - min n r)
local notation "Cross" => Matrix Pos Neg ℂ
local notation "Full" => Matrix (Pos ⊕ Neg) (Pos ⊕ Neg) ℂ
local notation "Std" => Matrix (Fin n) (Fin n) ℂ
local notation "K₊" => skewAdjoint.submodule ℝ (Matrix Pos Pos ℂ)
local notation "K₋" => skewAdjoint.submodule ℝ (Matrix Neg Neg ℂ)
local notation "V" => skewCommutant (signatureAdjoint n r) (1 : Std)
local notation "e" => signatureSplitFinEquiv n r
local notation "E" => Matrix.reindexAlgEquiv ℂ ℂ e

private theorem split_skew_iff (A : Matrix Pos Pos ℂ) (B : Cross)
    (C : Matrix Neg Pos ℂ) (D : Matrix Neg Neg ℂ) :
    signatureAdjoint n r (E (fromBlocks A B C D)) = -(E (fromBlocks A B C D)) ↔
      Aᴴ = -A ∧ Dᴴ = -D ∧ C = Bᴴ := by
  rw [signatureAdjoint_eq, ← reindex_signatureSplitForm,
    show (E (fromBlocks A B C D))ᴴ = E ((fromBlocks A B C D)ᴴ) from rfl,
    ← map_mul, ← map_mul, ← map_neg, (E).injective.eq_iff]
  simp only [signatureSplitForm, fromBlocks_conjTranspose, fromBlocks_multiply,
    fromBlocks_neg, Matrix.one_mul, Matrix.neg_mul, Matrix.mul_one, Matrix.mul_neg,
    Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, neg_neg, fromBlocks_inj, neg_inj]
  constructor
  · intro h
    exact ⟨h.1, h.2.2.2, h.2.2.1.symm⟩
  · rintro ⟨hA, hD, rfl⟩
    simp [hA, hD]

/-- Assemble the tangent coordinates in the actual signature Lie algebra. -/
def signatureBoostLieCoordinates :
    (Cross × (↥K₊ × ↥K₋)) ≃ₗ[ℝ] ↥V := by
  let F : (Cross × (↥K₊ × ↥K₋)) →ₗ[ℝ] Full :=
    signatureBoostBlockTangent.toLinearMap.comp
      ((LinearMap.id : Cross →ₗ[ℝ] Cross).prodMap (K₊.subtype.prodMap K₋.subtype))
  let R : Full ≃ₗ[ℝ] Std := Matrix.reindexLinearEquiv ℝ ℂ e e
  let L : (Cross × (↥K₊ × ↥K₋)) →ₗ[ℝ] ↥V :=
    (R.toLinearMap.comp F).codRestrict V fun x => by
      change signatureAdjoint n r (E (fromBlocks x.2.1.val x.1 x.1ᴴ x.2.2.val)) =
        -(E (fromBlocks x.2.1.val x.1 x.1ᴴ x.2.2.val)) ∧ _
      exact ⟨(split_skew_iff _ _ _ _).mpr ⟨x.2.1.property, x.2.2.property, rfl⟩,
        Commute.one_right _⟩
  refine LinearEquiv.ofBijective L ⟨?_, ?_⟩
  · rintro ⟨B, A, D⟩ ⟨B', A', D'⟩ heq
    have h := (E).injective (congrArg Subtype.val heq)
    change fromBlocks A.val B Bᴴ D.val = fromBlocks A'.val B' B'ᴴ D'.val at h
    rcases fromBlocks_inj.mp h with ⟨hA, hB, _, hD⟩
    exact Prod.ext hB (Prod.ext (Subtype.ext hA) (Subtype.ext hD))
  · intro X
    let M : Full := (E).symm X.val
    have hM : E (fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂) = X.val := by
      rw [fromBlocks_toBlocks, AlgEquiv.apply_symm_apply]
    obtain ⟨hA, hD, hC⟩ := (split_skew_iff _ _ _ _).mp (hM.symm ▸ X.property.1)
    refine ⟨(M.toBlocks₁₂, ⟨M.toBlocks₁₁, hA⟩, ⟨M.toBlocks₂₂, hD⟩), Subtype.ext ?_⟩
    change E (fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₁₂ᴴ M.toBlocks₂₂) = X.val
    rwa [← hC]

@[simp]
theorem signatureBoostLieCoordinates_apply (B : Cross) (A : K₊) (D : K₋) :
    (signatureBoostLieCoordinates (n := n) (r := r) (B, (A, D)) : Std) =
      E (signatureBoostBlockTangent (B, (A.val, D.val))) := rfl

private theorem trace_signature_reindex (M : Full) : trace (E M) = trace M :=
  Fintype.sum_equiv (e).symm _ _ fun _ => rfl

/-- The real trace is the sum of the two compact trace forms and twice the
real Euclidean pairing on the complex rectangular coordinates. -/
theorem re_trace_signatureBoostLieCoordinates_mul
    (B C : Cross) (A A' : K₊) (D D' : K₋) :
    (trace ((signatureBoostLieCoordinates (n := n) (r := r) (B, (A, D)) : Std) *
      (signatureBoostLieCoordinates (n := n) (r := r) (C, (A', D')) : Std))).re =
      (trace (A.val * A'.val)).re + (trace (D.val * D'.val)).re +
        2 * ∑ a : Pos, ∑ b : Neg, ((B a b).re * (C a b).re + (B a b).im * (C a b).im) := by
  rw [signatureBoostLieCoordinates_apply, signatureBoostLieCoordinates_apply,
    ← map_mul, trace_signature_reindex]
  exact re_trace_signatureBoostBlockTangent_mul B C A.val A'.val D.val D'.val

end

end Langlands.Shimura
