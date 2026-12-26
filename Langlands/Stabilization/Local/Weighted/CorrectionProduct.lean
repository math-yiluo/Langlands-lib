import Langlands.Stabilization.Local.Weighted.CorrectionLimit

/-! # Grouping prime coefficients by Levi before applying a correction -/

noncomputable section
open Classical Langlands.GMFamily

namespace Langlands.Stabilization.Local.Weighted

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The weight for each Levi is the sum of the prime coefficients of
the uncorrected family for all faces with this Levi. -/
def PrimeWeights (R : Finset E) (a : Submodule ℝ E)
    (v : Finset E → StrongDual ℝ a → ℂ) (w : leviSpaces R a → ℂ) : Prop :=
  ∀ L, w L = ∑ Q ∈ faces R a,
    if faceSpace R a Q = L.val then comparisonPrime R a v Q else 0

end Langlands.Stabilization.Local.Weighted
