import Langlands.Stabilization.Local.Weighted.TwistedCorrection

/-! # Regularity of the comparison for a system of functions on centralizers -/

open Classical Filter Topology Langlands.GMFamily Langlands.LocalField
open Langlands.Endoscopy.Weighted.LogGerm

universe u v

namespace Langlands.Stabilization.Local.Weighted

/-- The family identity and cancellation of singularities in the proof of MW II.1.9(4).
The ray sums are taken before restriction to the twisted split centre. -/
def TwistedCorrectionRegularity : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {I : Type} [Fintype I]
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a : Submodule ℝ E) (T U : Finset E) (ρ τ : E → E) (χ : a → I → ℚ),
    let X := (restrictedRoots a (T ∪ U)).erase 0
    let r := twistedCorrectionB a F T ρ χ
    let r₀ := twistedCorrectionB a F U τ χ
    let c := twistedComparison a F T U ρ τ χ
    let c₁ := twistedComparisonAtOne a F T U ρ τ χ
    (∀ t, r t = familyMul a (c t) (r₀ t)) ∧
    ((∀ β ∈ T, ∃ s : ℝ, ρ β = s • β) → (∀ β ∈ U, ∃ s : ℝ, τ β = s • β) →
      IsFamily R a c₁ ∧ ∀ t, IsFamily R a (r t) ∧ IsFamily R a (r₀ t) ∧ IsFamily R a (c t)) ∧
    ((∀ α ∈ X, χ α ≠ 0) →
      (∀ α ∈ X, ∀ q : ℚ, 0 < q → (q : ℝ) • α ∈ X → χ ((q : ℝ) • α) = q • χ α) →
      (∀ β ∈ T ∪ U, ∑ γ ∈ rationalRay T β, ρ γ = ∑ γ ∈ rationalRay U β, τ γ) →
      let l := 𝓝[offRationalWalls a F (T ∪ U) χ] (1 : Torus F I)
      l.NeBot ∧ ∀ᶠ t in l, c t = c₁)

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.TwistedCorrectionRegularity
