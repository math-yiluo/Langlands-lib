import Langlands.Stabilization.Local.Weighted.CorrectionLimit

/-! # Splitting a product at the spectral origin -/

noncomputable section

open Classical Langlands.GMFamily Langlands.Endoscopy.Weighted
open Langlands.Stabilization.Local.Weighted

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- The product formula at zero and the sum of the prime coefficients over
all parabolics with one fixed Levi component. -/
def RealProductStatement
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a : Submodule ℝ E) (c d : Finset E → StrongDual ℝ a → ℂ) : Prop :=
  IsRootSet R → IsLeviSpace R a → IsFamily R a c → IsFamily R a d →
  familyZeroValue R a (familyMul a c d) =
    ∑ Q ∈ faces R a,
      familyZeroValue (leviRoots R Q) a (fun S => c (Q ∪ S)) * comparisonPrime R a d Q ∧
  ∀ b : Submodule ℝ E, IsLeviSpace R b → b ≤ a →
    familyZeroValue R b (inducedFamily R b a d) =
      ∑ Q ∈ parabolics R b, comparisonPrime R a d Q

#check RealProductStatement

end Langlands.Stabilization.Local.WeightedReal
