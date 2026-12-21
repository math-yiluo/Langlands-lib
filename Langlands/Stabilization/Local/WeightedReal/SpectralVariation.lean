import Langlands.Stabilization.Local.Weighted.CorrectionLimit

/-! # Smooth variation of the values at spectral zero -/

noncomputable section

open Classical Filter Langlands.GMFamily Langlands.Endoscopy.Weighted
open Langlands.Stabilization.Local.Weighted
open scoped ContDiff Topology

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- Joint smoothness of the chamber entries gives smooth variation of the
spectral value. For the prime operation the smooth function interpolates
all existing limits, assuming the set of regular parameters is nonempty. -/
def SpectralVariationStatement
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (R : Finset E) (a : Submodule ℝ E) (c : V → Finset E → StrongDual ℝ a → ℂ) : Prop :=
  (∀ S ∈ parabolics R a, ContDiff ℝ ∞ (fun x : V × StrongDual ℝ a => c x.1 S x.2)) →
  (IsRootSet R → IsLeviSpace R a →
    (𝓝[weightRegular R a] 0).NeBot ∧
    ∃ g : V → ℂ, ContDiff ℝ ∞ g ∧ ∀ v, IsFamily R a (c v) →
      Tendsto (cM R a (c v)) (𝓝[weightRegular R a] 0) (𝓝 (g v)) ∧
      familyZeroValue R a (c v) = g v) ∧
  ∀ Q : Finset E, (primeRegular R a Q).Nonempty →
    (𝓝[primeRegular R a Q] 0).NeBot ∧
    ∃ g : V → ℂ, ContDiff ℝ ∞ g ∧ ∀ v z,
      Tendsto (dPrime R a (c v) Q) (𝓝[primeRegular R a Q] 0) (𝓝 z) →
      comparisonPrime R a (c v) Q = g v ∧ g v = z

end Langlands.Stabilization.Local.WeightedReal
