import Langlands.Endoscopy.Parameter.ParityComparisonStatement

/-! # Character twists of conjugate self-dual representations -/

namespace Langlands.Endoscopy.Parameter

open Matrix

universe u

/-- A conjugate-self-dual character shifts the parity by its value at the square. -/
theorem parityCharacterTwist : ParityCharacterTwistStatement.{u} := by
  intro Γ _ D N ρ χ hχ
  have cancel (g : Γ) : (χ (D.c g) : ℂ) * (χ g : ℂ) = 1 := by
    rw [hχ, Units.inv_mul]
  have square : (χ D.d : ℂ) * (χ D.d : ℂ) = 1 := by
    simpa only [D.fixed] using cancel D.d
  have twist (g : Γ) : (characterTwist ρ χ g).val = (χ g : ℂ) • (ρ g).val := by
    change (GeneralLinearGroup.scalar (Fin N) (χ g) * ρ g).val = _
    rw [Units.val_mul, GeneralLinearGroup.coe_scalar, scalar_apply, smul_eq_diagonal_mul]
  refine ⟨mul_self_eq_one_iff.mp square, ?_, ?_, ?_⟩
  · unfold IsConjugateSelfDual
    refine exists_congr fun A => forall_congr' fun g => ?_
    rw [← map_inv, twist, twist, map_inv, map_inv, hχ, inv_inv,
      transpose_smul, Matrix.mul_smul, Matrix.smul_mul, smul_right_inj (χ g).ne_zero]
  · intro ε
    unfold HasParity
    refine and_congr ?_ (exists_congr fun B => and_congr ?_ ?_)
    · rw [← mul_self_eq_one_iff, ← mul_self_eq_one_iff, mul_mul_mul_comm, square, mul_one]
    · unfold IsInvariantPairing
      refine and_congr_right fun _ => forall_congr' fun g => forall_congr' fun x =>
        forall_congr' fun y => ?_
      rw [twist, twist, smul_mulVec, smul_mulVec, map_smul B, LinearMap.smul_apply,
        map_smul, smul_smul, cancel, one_smul]
    · refine forall_congr' fun x => forall_congr' fun y => ?_
      rw [twist, smul_mulVec, map_smul, smul_eq_mul, ← mul_assoc, mul_assoc ε, square, mul_one]
  · apply MonoidHom.ext
    intro g
    change GeneralLinearGroup.det (GeneralLinearGroup.scalar (Fin N) (χ g) * ρ g) = _
    rw [map_mul, GeneralLinearGroup.det_scalar, Fintype.card_fin, MonoidHom.mul_apply,
      MonoidHom.pow_apply, MonoidHom.comp_apply]

end Langlands.Endoscopy.Parameter
