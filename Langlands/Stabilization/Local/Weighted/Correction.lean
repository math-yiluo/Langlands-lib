import Langlands.LinearAlgebra.GMFamilies

/-! # The root factors of the modified weighted orbital integral -/

noncomputable section
open Classical
open Langlands.GMFamily

namespace Langlands.Stabilization.Local.Weighted

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (a : Submodule ℝ E)

/-- Sum the projections of the centralizer coefficients over the roots restricting to `α`.
The roots and coefficients are represented in a common Euclidean space containing `a`. -/
def projectedRho (roots : Finset E) (ρη : E → E) (α : a) : a :=
  ∑ β ∈ roots with restrictedRoot a β = α, restrictedRoot a (ρη β)

/-- The normalized absolute value used as the base of the root power, at `x = α(t)`. -/
def rootBase {F : Type*} [Field F] (absF : AbsoluteValue F ℝ) (x : F) : ℝ :=
  absF (x - x⁻¹)

/-- The factor `r_α(γ,t;iΛ)` in the exponential convention, with
`b α = |α(t) - α(t)⁻¹|_F` in general position. -/
def rootCorrection (ρ : a → a) (b : a → ℝ) (α : a) (Λ : StrongDual ℝ a) : ℂ :=
  Complex.exp (Λ (ρ α) * (Complex.I * Real.log (b α)))

/-- The product over distinct positive restricted roots, at half the imaginary parameter. -/
def correctionFamily (ρ : a → a) (b : a → ℝ) (S : Finset E) (Λ : StrongDual ℝ a) : ℂ :=
  ∏ α ∈ restrictedRoots a S, rootCorrection a ρ b α ((2 : ℝ)⁻¹ • Λ)

/-- Arthur's original product, with a separate factor for each indivisible
centralizer root `β` above `α`. -/
def arthurCorrectionFamily (indiv : Finset E) (ρArt : E → ℝ) (coroot : E → E)
    (b : a → ℝ) (S : Finset E) (Λ : StrongDual ℝ a) : ℂ :=
  ∏ α ∈ restrictedRoots a S, ∏ β ∈ indiv with restrictedRoot a β = α,
    rootCorrection a (fun _ => ρArt β • restrictedRoot a (coroot β)) b α ((2 : ℝ)⁻¹ • Λ)

/-- The comparison product for the difference of projected coefficients,
in the order modified minus original. -/
def comparisonFamily (roots indiv : Finset E) (ρη : E → E) (ρArt : E → ℝ)
    (coroot : E → E) (b : a → ℝ) : Finset E → StrongDual ℝ a → ℂ :=
  correctionFamily a
    (projectedRho a roots ρη - projectedRho a indiv (fun β => ρArt β • coroot β)) b

end Langlands.Stabilization.Local.Weighted
