import Langlands.Endoscopy.Weighted.HeightSplitting
import Langlands.LinearAlgebra.GMFamilyOrthogonalSetLimitStatement

/-! # The finite polynomial of a logarithmic weight -/

noncomputable section

open Classical Langlands.GMFamily Langlands.Endoscopy.Weighted

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- On a regular spectral line the degree of the weight is the relative
rank. In logarithmic coordinates its coefficients are independent of the
values of the logarithms. -/
def LogarithmicWeightStatement
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a : Submodule ℝ E) : Prop :=
  IsRootSet R → IsLeviSpace R a →
  let n := Module.finrank ℝ (relativeSpace R a)
  ∀ Λ ∈ weightRegular R a,
    (∀ (z : Finset E → ℂ) (c : Finset E → StrongDual ℝ a → ℂ), IsFamily R a c →
      (∀ P ∈ parabolics R a, ∀ t : ℝ, c P (t • Λ) = Complex.exp (z P * t)) →
      familyZeroValue R a c =
        (∑ P ∈ parabolics R a, z P ^ n * (theta a P Λ)⁻¹) / (n.factorial : ℂ)) ∧
    ∀ (I : Type) [Fintype I] (b : Finset E → I → ℂ),
      ∃ B : (Fin n → I) → ℂ, ∀ (u : I → ℝ) (c : Finset E → StrongDual ℝ a → ℂ),
        IsFamily R a c →
        (∀ P ∈ parabolics R a, ∀ t : ℝ,
          c P (t • Λ) = Complex.exp ((∑ i, b P i * u i) * t)) →
        familyZeroValue R a c = ∑ j : Fin n → I, B j * (∏ k, u (j k) : ℝ)

#check LogarithmicWeightStatement

end Langlands.Stabilization.Local.WeightedReal
