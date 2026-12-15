import Langlands.Endoscopy.Parameter.ParityComparisonStatement

/-! # Transport of conjugate self-duality and parity under a change of basis -/

namespace Langlands.Endoscopy.Parameter

open Matrix

universe u

variable {Γ : Type u} [Group Γ] {N : ℕ} {ρ σ : Γ →* GL (Fin N) ℂ}

/-- Pull back the intertwiner and the bilinear form along an equivalence from `σ` to `ρ`. -/
private theorem pullbackDualityAndParity (D : ConjugationData Γ) (Q : GL (Fin N) ℂ)
    (hQ : ∀ g, Q.val * (σ g).val = (ρ g).val * Q.val) :
    (IsConjugateSelfDual D ρ → IsConjugateSelfDual D σ) ∧
    (∀ ε, HasParity D ρ ε → HasParity D σ ε) := by
  constructor
  · rintro ⟨A, hA⟩
    let T := GeneralLinearGroup.mkOfDetNeZero Q.valᵀ (by
      rw [det_transpose]
      exact GeneralLinearGroup.det_ne_zero Q)
    refine ⟨T * A * Q, fun g => ?_⟩
    have ht := congrArg Matrix.transpose (hQ (D.c g)⁻¹)
    rw [map_inv, map_inv, transpose_mul, transpose_mul] at ht
    change Q.valᵀ * A.val * Q.val * (σ g).val =
      ((σ (D.c g))⁻¹).valᵀ * (Q.valᵀ * A.val * Q.val)
    rw [mul_assoc, hQ, ← mul_assoc, mul_assoc _ A.val, hA,
      ← mul_assoc, ← ht]
    simp only [mul_assoc]
  · rintro ε ⟨hε, B, ⟨hB, hinv⟩, hsym⟩
    let e := (GeneralLinearGroup.toLin Q).toLinearEquiv
    refine ⟨hε, LinearMap.BilinForm.congr e.symm B, ⟨hB.congr e.symm, ?_⟩, ?_⟩
    · intro g x y
      change B (Q.val *ᵥ ((σ (D.c g)).val *ᵥ x)) (Q.val *ᵥ ((σ g).val *ᵥ y)) =
        B (Q.val *ᵥ x) (Q.val *ᵥ y)
      rw [mulVec_mulVec, mulVec_mulVec, hQ, hQ, ← mulVec_mulVec, ← mulVec_mulVec, hinv]
    · intro x y
      change B (Q.val *ᵥ x) (Q.val *ᵥ y) =
        ε * B (Q.val *ᵥ y) (Q.val *ᵥ ((σ D.d).val *ᵥ x))
      rw [mulVec_mulVec, hQ, ← mulVec_mulVec, hsym]

/-- Conjugating the representation preserves duality, each parity and the determinant character. -/
theorem parityChangeBasis : ParityChangeBasisStatement.{u} := by
  intro Γ _ D N ρ P
  have fwd := pullbackDualityAndParity (ρ := changeBasis ρ P) (σ := ρ) D P (by
    intro g
    rw [← Units.val_mul, ← Units.val_mul]
    change (P * ρ g).val = (P * ρ g * P⁻¹ * P).val
    rw [inv_mul_cancel_right])
  have rev := pullbackDualityAndParity (ρ := ρ) (σ := changeBasis ρ P) D P⁻¹ (by
    intro g
    rw [← Units.val_mul, ← Units.val_mul]
    change (P⁻¹ * (P * ρ g * P⁻¹)).val = (ρ g * P⁻¹).val
    rw [← mul_assoc, inv_mul_cancel_left])
  refine ⟨⟨fwd.1, rev.1⟩, fun ε => ⟨fwd.2 ε, rev.2 ε⟩, ?_⟩
  apply MonoidHom.ext
  intro g
  change GeneralLinearGroup.det (P * ρ g * P⁻¹) = GeneralLinearGroup.det (ρ g)
  rw [map_mul, map_mul, map_inv, mul_comm (GeneralLinearGroup.det P), mul_inv_cancel_right]

end Langlands.Endoscopy.Parameter
