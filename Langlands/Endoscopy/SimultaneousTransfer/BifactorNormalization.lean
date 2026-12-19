import Langlands.Endoscopy.SimultaneousTransfer.Bifactor

namespace Langlands.Endoscopy.SimultaneousTransfer

universe u v

/-- The cohomological terms are transitive exactly when prescribing one value
uniquely determines a transfer factor with the given ratios. -/
theorem bifactorNormalization : BifactorNormalizationStatement.{u,v} := by
  intro F _ _ _ _ D b x c
  have ratio (a d e : ℂˣ) : a * d⁻¹ * (d * e⁻¹) = a * e⁻¹ := by
    rw [mul_assoc, inv_mul_cancel_left]
  have trans : b.Transitive ↔ ∀ y z w, b.relative y z * b.relative z w = b.relative y w := by
    unfold Bifactor.Transitive Bifactor.relative
    refine forall_congr' fun y => forall_congr' fun z => forall_congr' fun w => ?_
    rw [mul_mul_mul_comm, ratio, mul_right_inj]
  rw [trans]
  constructor
  · intro h
    refine ⟨fun y => b.relative y x * c, ⟨?_, ?_⟩, ?_⟩
    · intro y z
      rw [mul_inv_eq_iff_eq_mul, ← mul_assoc, h y z x]
    · have hxx : b.relative x x = 1 := mul_eq_left.mp (h x x x)
      simp only [hxx, one_mul]
    · rintro Δ ⟨hΔ, hc⟩
      funext y
      rw [← hc, ← hΔ y x, inv_mul_cancel_right]
  · rintro ⟨Δ, ⟨hΔ, _⟩, _⟩ y z w
    rw [← hΔ y z, ← hΔ z w, ← hΔ y w, ratio]

end Langlands.Endoscopy.SimultaneousTransfer
