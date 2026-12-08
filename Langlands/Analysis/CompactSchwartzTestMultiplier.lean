import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.TestFunction

/-! # Multiplying Schwartz functions by fixed-support tests -/

noncomputable section

open Function Filter TopologicalSpace
open scoped Distributions SchwartzMap Topology

set_option autoImplicit false

namespace Langlands.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Compacts E}

/-- Multiplication by a fixed-support smooth test, from Schwartz functions to
the space of tests with the same support bound. -/
def compactSchwartzTestMultiplier (χ : 𝓓_{K}(E, ℂ)) : 𝓢(E, ℂ) →L[ℂ] 𝓓_{K}(E, ℂ) := by
  have hχ : (χ : E → ℂ).HasTemperateGrowth :=
    (χ.hasCompactSupport.toSchwartzMap χ.contDiff).hasTemperateGrowth
  let M := SchwartzMap.smulLeftCLM ℂ (χ : E → ℂ)
  have hM (f : 𝓢(E, ℂ)) (x : E) : M f x = χ x * f x := by
    dsimp only [M]
    rw [SchwartzMap.smulLeftCLM_apply_apply hχ]
    rfl
  let L (f : 𝓢(E, ℂ)) : 𝓓_{K}(E, ℂ) :=
    ⟨M f, (M f).smooth ⊤, fun x hx ↦ by simp [hM, χ.zero_on_compl hx]⟩
  refine
    { toFun := L
      map_add' := fun f g ↦ ContDiffMapSupportedIn.ext fun x ↦ by
        change M (f + g) x = M f x + M g x
        rw [map_add, FunLike.coe_add, Pi.add_apply]
      map_smul' := fun c f ↦ ContDiffMapSupportedIn.ext fun x ↦ by
        change M (c • f) x = c • M f x
        rw [map_smul, FunLike.coe_smul, Pi.smul_apply]
      cont := ?_ }
  rw [continuous_iff_continuousAt]
  intro f
  apply ((ContDiffMapSupportedIn.withSeminorms ℂ E ℂ ⊤ K).tendsto_nhds L (L f)).2
  intro n ε hε
  have hm := ((schwartz_withSeminorms ℂ E ℂ).tendsto_nhds M (M f)).1
    (M.continuous.continuousAt (x := f)) (0, n) ε hε
  filter_upwards [hm] with g hg
  have hb : 0 ≤ SchwartzMap.seminorm ℂ 0 n (M g - M f) := apply_nonneg _ _
  refine lt_of_le_of_lt ((ContDiffMapSupportedIn.seminorm_top_le_iff ℂ hb n (L g - L f)).2 ?_) hg
  intro x _
  change ‖iteratedFDeriv ℝ n (fun y ↦ M g y - M f y) x‖ ≤ _
  simpa only [pow_zero, one_mul, FunLike.coe_sub, Pi.sub_def] using
    SchwartzMap.le_seminorm ℂ 0 n (M g - M f) x

@[simp]
theorem compactSchwartzTestMultiplier_apply (χ : 𝓓_{K}(E, ℂ))
    (f : 𝓢(E, ℂ)) (x : E) :
    compactSchwartzTestMultiplier χ f x = χ x * f x := by
  have hχ : (χ : E → ℂ).HasTemperateGrowth :=
    (χ.hasCompactSupport.toSchwartzMap χ.contDiff).hasTemperateGrowth
  change SchwartzMap.smulLeftCLM ℂ (χ : E → ℂ) f x = _
  rw [SchwartzMap.smulLeftCLM_apply_apply hχ]
  rfl

end Langlands.Analysis
