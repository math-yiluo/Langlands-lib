import Langlands.Endoscopy.Nonstandard.DualCenterCoefficient
import Langlands.Endoscopy.Nonstandard.DualCenterKernelProof

/-! # Normalization of the dual Levi center coefficient -/

namespace Langlands.Endoscopy.Nonstandard.DualCenterData

/-- Normalization cancels one copy of the common multiplier per omitted orbit. -/
theorem coefficient {Γ I Ω : Type*} [Group Γ] [Finite Γ] [Finite I] [Fintype Ω]
    (D : DualCenterData Γ I Ω) (N : D.Clearing) : CoefficientStatement D N := by
  classical
  have normalized (P : D.Clearing) : P.coefficient = ∏ u : ↥(D.leviᶜ), D.b u := by
    have hn : (P.n : ℚ) ≠ 0 := (Nat.cast_pos.mpr P.pos).ne'
    rw [Clearing.coefficient, (kernel D P).2.2, Nat.cast_prod]
    simp only [P.eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, rank]
    exact inv_mul_cancel_left₀ (pow_ne_zero _ hn) _
  exact ⟨normalized N, fun N' => (normalized N).trans (normalized N').symm⟩

end Langlands.Endoscopy.Nonstandard.DualCenterData
