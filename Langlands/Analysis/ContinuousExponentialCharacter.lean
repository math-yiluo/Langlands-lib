import Langlands.Analysis.ContinuousCharacterReal
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-! # Continuous characters of `ℝ` and of the positive reals

A continuous function `f : ℝ → ℂ` with `f 0 = 1` and `f (x + y) = f x * f y` is an exponential
`x ↦ exp (c * x)` (`Langlands.ContinuousCharacterReal.exists_eq_exp`). Consequently a
continuous function `χ` on the positive reals with `χ 1 = 1` and `χ (r * t) = χ r * χ t` is a
complex power `r ↦ r ^ s` (`Langlands.Analysis.exists_eq_cpow_of_continuous`).

See `ContinuousExponentialCharacter.md`.
-/

noncomputable section

open scoped Topology

set_option autoImplicit false

namespace Langlands.Analysis

/-- **Continuous characters of the positive reals are complex powers.** -/
theorem exists_eq_cpow_of_continuous (χ : ℝ → ℂ) (hχ : ContinuousOn χ (Set.Ioi 0)) (h1 : χ 1 = 1)
    (hmul : ∀ r t, 0 < r → 0 < t → χ (r * t) = χ r * χ t) :
    ∃ s : ℂ, ∀ r, 0 < r → χ r = (r : ℂ) ^ s := by
  have hcont : Continuous fun x : ℝ => χ (Real.exp x) :=
    hχ.comp_continuous Real.continuous_exp fun x => Real.exp_pos x
  obtain ⟨c, hc⟩ := Langlands.ContinuousCharacterReal.exists_eq_exp (φ := fun x => χ (Real.exp x)) hcont
    (by simpa using h1) fun x y => by
      simp only [Real.exp_add]
      exact hmul _ _ (Real.exp_pos x) (Real.exp_pos y)
  refine ⟨c, fun r hr => ?_⟩
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [Complex.cpow_def_of_ne_zero hr', ← Complex.ofReal_log hr.le, mul_comm]
  have := hc (Real.log r)
  rwa [Real.exp_log hr] at this

end Langlands.Analysis
