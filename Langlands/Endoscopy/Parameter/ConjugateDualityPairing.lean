import Langlands.Endoscopy.Parameter.ParityComparisonStatement

/-!
# The invariant pairing criterion for conjugate self-duality
-/

namespace Langlands.Endoscopy.Parameter

open Matrix

universe u

/-- Invariance of the form with Gram matrix `A` under `(C,R)` is the
intertwining equation from `R` to the contragredient of `C`. -/
private theorem gram_invariant_iff {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (C R : GL (Fin N) ℂ) :
    (∀ x y, A.toBilin' (C.val *ᵥ x) (R.val *ᵥ y) = A.toBilin' x y) ↔
      A * R.val = (C⁻¹).valᵀ * A := by
  have comp : (∀ x y, A.toBilin' (C.val *ᵥ x) (R.val *ᵥ y) = A.toBilin' x y) ↔
      A.toBilin'.comp C.val.toLin' R.val.toLin' = A.toBilin' := by
    constructor
    · intro h
      exact LinearMap.ext fun x => LinearMap.ext fun y => h x y
    · intro h x y
      exact LinearMap.congr_fun (LinearMap.congr_fun h x) y
  rw [comp, Matrix.toBilin'_comp, Matrix.toBilin'.injective.eq_iff, mul_assoc]
  constructor
  · intro h
    calc
      A * R.val = (C⁻¹).valᵀ * (C.valᵀ * (A * R.val)) := by
        rw [← mul_assoc, ← transpose_mul, C.mul_inv, transpose_one, one_mul]
      _ = (C⁻¹).valᵀ * A := by rw [h]
  · intro h
    rw [h, ← mul_assoc, ← transpose_mul, C.inv_mul, transpose_one, one_mul]

/-- A representation is conjugate self-dual exactly when it admits a
nondegenerate bilinear pairing invariant under the conjugate and original actions. -/
theorem conjugateDualityPairing : ConjugateDualityPairingStatement.{u} := by
  intro Γ _ D N ρ
  constructor
  · rintro ⟨A, hA⟩
    refine ⟨A.val.toBilin', LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero.mpr
      (GeneralLinearGroup.det_ne_zero A), fun g => ?_⟩
    exact (gram_invariant_iff A.val (ρ (D.c g)) (ρ g)).mpr (hA g)
  · rintro ⟨B, hB, h⟩
    obtain ⟨A, rfl⟩ := Matrix.toBilin'.surjective B
    have hdet := LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero.mp hB
    refine ⟨GeneralLinearGroup.mkOfDetNeZero A hdet, fun g => ?_⟩
    exact (gram_invariant_iff A (ρ (D.c g)) (ρ g)).mp (h g)

end Langlands.Endoscopy.Parameter
