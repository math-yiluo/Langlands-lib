import Langlands.Analysis.DistributionSymbolSupport

/-! # Local annihilation by powers of smooth functions -/

namespace Langlands.Analysis

open TopologicalSpace
open scoped ContDiff Distributions

universe u

/-- Near each point of the support, a smooth function vanishing on the support
has a positive power annihilating the distribution. -/
def DistributionSupportPower : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω : Opens E} (T : 𝓓(Ω, ℂ) →L[ℂ] ℂ) (p : E → ℝ) (hp : ContDiff ℝ ∞ p),
    (∀ x ∈ Ω, x ∈ Distribution.dsupport T → p x = 0) →
    ∀ x ∈ Ω, x ∈ Distribution.dsupport T →
      ∃ m : ℕ, 0 < m ∧ x ∉ Distribution.dsupport (fun a : 𝓓(Ω, ℂ) =>
        T (multiplyTest (fun y => (p y : ℂ) ^ m) ((Complex.ofRealCLM.contDiff.comp hp).pow m) a))

end Langlands.Analysis
