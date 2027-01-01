import Langlands.Analysis.DistributionSymbolSupport

/-! # Distribution eigenvectors for positively graded linear fields -/

namespace Langlands.Analysis

open TopologicalSpace Module
open scoped Distributions

universe u v

/-- A joint eigendistribution for positively graded fields vanishes if at each
point of its support some infinitesimal stabilizer has nonreal eigenvalue. -/
def LinearFieldDistributionVanishing : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω : Opens E} {ι : Type v} [Fintype ι] (L : ι → End ℝ E) (z : ι → ℂ)
    (T : 𝓓(Ω, ℂ) →L[ℂ] ℂ),
    (∃ H : End ℝ E, ∀ i, ∃ w : ℝ, 1 ≤ w ∧ H * L i - L i * H = w • L i) →
    (∀ i (a b : 𝓓(Ω, ℂ)), (∀ x, b x = fderiv ℝ a x (L i x)) → T b = z i * T a) →
    (∀ x ∈ Ω, x ∈ Distribution.dsupport T → ∃ c : ι → ℝ,
      ∑ i, c i • L i x = 0 ∧ ∑ i, c i * (z i).im ≠ 0) → T = 0

end Langlands.Analysis
