import Langlands.Stabilization.Local.Archimedean.GammaOne

/-! # Vertical bounds for the factor `Γ₁` of MW IX.5.4 (5)

The one-dimensional estimate also allows real parts equal to a pole if the complex variable stays
a fixed positive distance from the poles. For compact sets of real parts avoiding the nonzero
integers it bounds the derivatives on the entire tube. -/

noncomputable section

open Complex

namespace Langlands.Stabilization.Local.Archimedean

/-- Bounds for `Γ₁` on a bounded range of real parts away from its poles, and the resulting
holomorphy and uniform derivative bounds on each pole-free tube, including the imaginary axis. -/
def GammaOneBoundsStatement : Prop :=
  (∀ B δ : ℝ, 0 < δ → ∀ n : ℕ, ∃ C : ℝ, ∀ s : ℂ, |s.re| ≤ B →
    (∀ k : ℤ, k ≠ 0 → δ ≤ ‖s - k‖) → ‖iteratedDeriv n gammaOneReg s‖ ≤ C) ∧
  (∀ K : Set ℝ, IsCompact K → (∀ k : ℤ, k ≠ 0 → (k : ℝ) ∉ K) →
    AnalyticOnNhd ℂ gammaOneReg {s : ℂ | s.re ∈ K} ∧
    ∀ n : ℕ, ∃ C : ℝ, ∀ s : ℂ, s.re ∈ K → ‖iteratedDeriv n gammaOneReg s‖ ≤ C)

end Langlands.Stabilization.Local.Archimedean
