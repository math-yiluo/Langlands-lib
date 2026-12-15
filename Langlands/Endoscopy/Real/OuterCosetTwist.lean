import Langlands.Endoscopy.Real.OuterCosetStatement

/-! # Cancellation of simultaneous twists on the inverse component -/

namespace Langlands.Endoscopy.Real

universe uC uA uG uV

/-- The two character factors cancel before applying a linear functional. -/
theorem outerCosetTwist : OuterCosetTwistStatement.{uC, uA, uG, uV} := by
  intro C _ A _ G _ V _ _ q η α π ρ P χ s
  have hop (g : G) : weightedCosetOperator ρ P s g =
      weightedCosetOperator (ρ.twist χ) (P.twist χ) s g := by
    change (ρ.val s : ℂ) • P.val ⟨g, q (s⁻¹)⟩ =
      ((χ (q s) * ρ.val s : ℂˣ) : ℂ) • (χ (q (s⁻¹)) : ℂ) • P.val ⟨g, q (s⁻¹)⟩
    rw [smul_smul, ← Units.val_mul, mul_right_comm (χ (q s)), map_inv, map_inv,
      mul_inv_cancel, one_mul]
  refine ⟨hop, fun L => ?_⟩
  have hL (g : G) : (ρ.val s : ℂ) * L (P.val ⟨g, q (s⁻¹)⟩) =
      ((ρ.twist χ).val s : ℂ) * L ((P.twist χ).val ⟨g, q (s⁻¹)⟩) := by
    simpa only [weightedCosetOperator, map_smul, smul_eq_mul] using congrArg L (hop g)
  refine ⟨hL, fun t b => ?_⟩
  simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g _
  rw [mul_left_comm _ (b g), hL g, mul_left_comm (b g)]

end Langlands.Endoscopy.Real
