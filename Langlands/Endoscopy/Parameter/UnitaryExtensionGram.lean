import Langlands.Endoscopy.Parameter.UnitaryExtension

/-!
# Gram relations for a fixed lift

The two matrix calculations in Mok's Lemma 2.2.1, equations (2.2.7)–(2.2.8).
-/

namespace Langlands.Endoscopy.Parameter.UnitaryExtension

open Matrix Shimura.KottwitzDual

variable {N : ℕ}

private lemma phi_theta (X : GL (Fin N) ℂ) :
    signedAntidiagonalUnit N ℂ * theta N X =
      transposeInv N ℂ X * signedAntidiagonalUnit N ℂ := by
  rw [theta, glTwist_one, twist_apply, ← mul_assoc, ← mul_assoc,
    signedAntidiagonalUnit_mul_self_comm, mul_assoc, mul_inv_cancel_right]

private lemma invariant_iff (A C X Y : GL (Fin N) ℂ) (h : A * C = signedAntidiagonalUnit N ℂ) :
    Y * C = C * theta N X ↔ X.valᵀ * A.val * Y.val = A.val := by
  rw [← mul_right_inj A, ← mul_assoc, ← mul_assoc A C, h, phi_theta, ← h,
    ← mul_assoc, mul_left_inj, ← inv_mul_eq_iff_eq_mul, ← mul_assoc, ← Units.val_inj]
  rfl

private lemma signed_square (C : GL (Fin N) ℂ) :
    let A := signedAntidiagonalUnit N ℂ * C⁻¹
    (A * (C * theta N C)).val = ((-1 : ℂ) ^ (N - 1)) • A.valᵀ := by
  dsimp only
  rw [← mul_assoc, inv_mul_cancel_right, theta, glTwist_one, twist_apply,
    ← mul_assoc, ← mul_assoc]
  change signedAntidiagonal N ℂ * signedAntidiagonal N ℂ * (C⁻¹).valᵀ *
    (signedAntidiagonal N ℂ)ᵀ = _ • (signedAntidiagonal N ℂ * (C⁻¹).val)ᵀ
  rw [signedAntidiagonal_mul_self, scalar_apply, ← smul_one_eq_diagonal,
    Matrix.smul_mul, one_mul, Matrix.smul_mul, transpose_mul]

/-- The extension equations at `C` are equivalent to the two Gram identities for `Φ C⁻¹`. -/
theorem gram : GramStatement := by
  intro W _ H l N _ ρ C A
  refine and_congr (forall_congr' fun h => invariant_iff A C _ _ (inv_mul_cancel_right _ _)) ?_
  rw [← mul_right_inj A, ← Units.val_inj, signed_square C, Units.val_mul A,
    ← inv_smul_eq_iff₀ (show (-1 : ℂ) ^ (N - 1) ≠ 0 by simp), ← inv_pow, inv_neg, inv_one]

end Langlands.Endoscopy.Parameter.UnitaryExtension
