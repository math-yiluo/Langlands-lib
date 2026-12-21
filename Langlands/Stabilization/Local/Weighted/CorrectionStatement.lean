import Langlands.Stabilization.Local.Weighted.Correction

/-! # Family and comparison identities for the correction factors -/

open Langlands.GMFamily

universe u

namespace Langlands.Stabilization.Local.Weighted

/-- The finite-root calculation underlying the comparison in MW II.1.5.
Only the family conditions need the projected coefficients to lie in the root lines. -/
def CorrectionFamilyLaws : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a : Submodule ℝ E) (roots indiv : Finset E) (ρη : E → E)
    (ρArt : E → ℝ) (coroot : E → E) (b : a → ℝ),
    let ρ := projectedRho a roots ρη
    let ρ₀ := projectedRho a indiv (fun β => ρArt β • coroot β)
    let r := correctionFamily a ρ b
    let r₀ := arthurCorrectionFamily a indiv ρArt coroot b
    let c := comparisonFamily a roots indiv ρη ρArt coroot b
    r₀ = correctionFamily a ρ₀ b ∧
    r = familyMul a c r₀ ∧
    (∀ S : Finset E, r S 0 = 1 ∧ r₀ S 0 = 1 ∧ c S 0 = 1) ∧
    ((∀ α ∈ restrictedRoots a R, α ≠ 0 → ∃ t : ℝ, ρ α = t • α) →
      (∀ α ∈ restrictedRoots a R, α ≠ 0 → ∃ t : ℝ, ρ₀ α = t • α) →
      IsFamily R a r ∧ IsFamily R a r₀ ∧ IsFamily R a c)

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.CorrectionFamilyLaws
