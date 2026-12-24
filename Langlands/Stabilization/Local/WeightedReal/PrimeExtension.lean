import Langlands.Stabilization.Local.Weighted.CorrectionLimit

/-! # Smooth extension of the prime coefficients -/

noncomputable section

open Classical Filter Langlands.GMFamily Langlands.Endoscopy.Weighted
open Langlands.Stabilization.Local.Weighted
open scoped ContDiff Topology

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- All the prime coefficients of a smooth family have smooth spectral
extensions. In particular their limits at zero exist on the regular set. -/
def PrimeExtensionStatement
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a : Submodule ℝ E) (d : Finset E → StrongDual ℝ a → ℂ) : Prop :=
  IsRootSet R → IsLeviSpace R a → IsFamily R a d →
  ∀ Q ∈ faces R a, Dense (primeRegular R a Q) ∧
    (𝓝[primeRegular R a Q] 0).NeBot ∧
    (∃ g : StrongDual ℝ a → ℂ, ContDiff ℝ ∞ g ∧
      Set.EqOn (dPrime R a d Q) g (primeRegular R a Q) ∧ g 0 = comparisonPrime R a d Q) ∧
    Tendsto (dPrime R a d Q) (𝓝[primeRegular R a Q] 0) (𝓝 (comparisonPrime R a d Q))

#check PrimeExtensionStatement

end Langlands.Stabilization.Local.WeightedReal
