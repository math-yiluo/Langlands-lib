import Langlands.Endoscopy.Weighted.TwistedUnitIntegral
import Langlands.LinearAlgebra.GMFamilyOrthogonalSetLimitStatement

/-! # Regular limit and invariance of the twisted weight -/

namespace Langlands.Endoscopy.Weighted

open GMFamily Filter
open scoped Topology

universe u

/-- For negative heights forming a positive orthogonal set, the regular
limit exists, agrees with continuous extension and is invariant under a
common shift of all heights on parabolics. -/
def TwistedWeightLimitStatement : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a : Submodule ℝ E), IsRootSet R → IsLeviSpace R a →
    Dense (weightRegular R a) ∧
    ∀ H : Finset E → a, IsPositiveOrthogonalSet R a (-H) →
      IsFamily R a (heightFamily a H) ∧
      Tendsto (cM R a (heightFamily a H)) (𝓝[weightRegular R a] 0) (𝓝 (twistedWeight R a H)) ∧
      (∀ f : StrongDual ℝ a → ℂ, ContinuousAt f 0 →
        Set.EqOn f (cM R a (heightFamily a H)) (weightRegular R a) →
        twistedWeight R a H = f 0) ∧
      ∀ (H' : Finset E → a) (z : a), (∀ P ∈ parabolics R a, H' P = z + H P) →
        twistedWeight R a H' = twistedWeight R a H

end Langlands.Endoscopy.Weighted
