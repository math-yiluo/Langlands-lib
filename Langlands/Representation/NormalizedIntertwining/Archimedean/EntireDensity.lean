import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Nonvanishing sets of entire functions on `ℂ^ι` are dense
-/

namespace Langlands.NormalizedIntertwining.Archimedean

open Filter Topology

/-- An entire function on `ℂ^ι` that does not vanish identically has a dense set of
nonzeros. -/
theorem dense_ne_zero_of_differentiable {ι : Type} [Fintype ι] {f : (ι → ℂ) → ℂ}
    (hf : Differentiable ℂ f) (h : ∃ t, f t ≠ 0) : Dense {t | f t ≠ 0} := by
  obtain ⟨t₁, ht₁⟩ := h
  rw [dense_iff_inter_open]
  intro U hU ⟨t₀, ht₀⟩
  by_contra hne
  have hzero : ∀ t ∈ U, f t = 0 := by
    intro t ht
    by_contra hft
    exact hne ⟨t, ht, hft⟩
  let line : ℂ → ι → ℂ := fun z => t₀ + z • (t₁ - t₀)
  have hline : Continuous line := by fun_prop
  let g : ℂ → ℂ := fun z => f (line z)
  have hg : Differentiable ℂ g := by
    have : Differentiable ℂ line := by fun_prop
    exact hf.comp this
  have hev : g =ᶠ[𝓝 0] 0 := by
    have hU0 : line ⁻¹' U ∈ 𝓝 (0 : ℂ) := by
      apply hline.continuousAt.preimage_mem_nhds
      simpa [line] using hU.mem_nhds ht₀
    filter_upwards [hU0] with z hz
    exact hzero _ hz
  have hA : AnalyticOnNhd ℂ g Set.univ := fun z _ => hg.analyticAt z
  have hall := hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (Set.mem_univ 0) hev
  have h1 : g 1 = 0 := hall (Set.mem_univ 1)
  apply ht₁
  simpa [g, line] using h1

end Langlands.NormalizedIntertwining.Archimedean
