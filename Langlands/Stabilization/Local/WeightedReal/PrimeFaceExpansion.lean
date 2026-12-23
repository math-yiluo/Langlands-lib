import Langlands.Stabilization.Local.Weighted.CorrectionLimit

/-! # Triangular expansion by prime coefficients at a real spectral parameter -/

noncomputable section

open Classical Filter Langlands.GMFamily Langlands.Endoscopy.Weighted

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- Isolate any face in the product formula for a smooth family. All
denominators are nonzero off one finite set of spectral hyperplanes. -/
def PrimeFaceExpansionStatement
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a : Submodule ℝ E) (d : Finset E → StrongDual ℝ a → ℂ) : Prop :=
  IsRootSet R → IsLeviSpace R a → IsFamily R a d →
  ∃ Z : Finset a, (0 : a) ∉ Z ∧ ∀ Λ : StrongDual ℝ a, (∀ z ∈ Z, Λ z ≠ 0) →
    ∀ Q ∈ faces R a,
      let b := faceSpace R a Q
      let μ := restrictParam a b Λ
      let F := (faces R a).filter (· ⊆ Q)
      Λ ∈ primeRegular R a Q ∧
      (∀ K ∈ F, theta b (Q ∩ leviRoots R K) μ ≠ 0) ∧
      famRestrict R a d Q Λ =
        ∑ K ∈ F, theta b Q μ * (theta b (Q ∩ leviRoots R K) μ)⁻¹ * dPrime R a d K Λ

#check PrimeFaceExpansionStatement

end Langlands.Stabilization.Local.WeightedReal
