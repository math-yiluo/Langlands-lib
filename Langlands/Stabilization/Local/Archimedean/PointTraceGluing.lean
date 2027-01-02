import Langlands.Stabilization.Local.Archimedean.RealPointTrace

/-! # Gluing the local finite-order estimates for pointwise traces -/
noncomputable section
set_option autoImplicit false
open scoped ContDiff
namespace Langlands.Stabilization.Local.Archimedean
namespace WeylTrace
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {S : AffineSpectrum.{0,0,0,0} F} (U : WeylTrace S)

def JointBound (s : Set E) (ρ : E → ℝ) (ξ : E → S.Coeff) (i : S.H) (j : ℕ) : Prop :=
  let _ := U.norm
  let _ := U.space
  ∃ (d N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ x ∈ s, ∀ y : S.X i,
    ρ x ^ d * ‖iteratedFDeriv ℝ j (fun p : E × S.X i => ξ p.1 i p.2) (x, y)‖ ≤
      C * (1 + ‖y‖) ^ N

/-- Pointwise formulas, joint differentiability and uniform bounds at a finite order. -/
def LocalExpansion (s : Set E) (ρ : E → ℝ) (J : E → F → ℂ) (ξ : E → S.Coeff)
    (m : ℕ) : Prop :=
  let _ := U.norm
  let _ := U.space
  (∀ x ∈ s, U.PointSolution (ξ x) (J x)) ∧
  (∀ i, ∀ x ∈ s, ∀ y : S.X i, ContDiffAt ℝ m (fun p : E × S.X i => ξ p.1 i p.2) (x, y)) ∧
  ∀ i, ∀ j ≤ m, U.JointBound s ρ ξ i j

/-- The compact set in the estimate may contain singular points. -/
def SmoothExpansion (Ω s : Set E) (ρ : E → ℝ) (J : E → F → ℂ) (ξ : E → S.Coeff) : Prop :=
  let _ := U.norm
  let _ := U.space
  (∀ x ∈ s, U.PointSolution (ξ x) (J x)) ∧
  (∀ i, ∀ x ∈ s, ∀ y : S.X i, ContDiffAt ℝ ∞ (fun p : E × S.X i => ξ p.1 i p.2) (x, y)) ∧
  ∀ K ⊆ Ω, IsCompact K → ∀ i j, U.JointBound (s ∩ K) ρ ξ i j

end WeylTrace

/-- The uniqueness argument at the end of IX.8.7 in fixed torus coordinates. -/
def PointTraceGluingStatement : Prop :=
  AffineSeparationStatement.{0,0,0,0} → PolynomialTraceSeparationStatement →
  ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : AffineSpectrum.{0,0,0,0} F} (U : WeylTrace S) (Ω s : Set E)
    (ρ : E → ℝ) (J : E → F → ℂ), U.Multipliers → IsOpen s → s ⊆ Ω →
    (∀ x ∈ s, 0 < ρ x) → (∀ K ⊆ Ω, IsCompact K → ∃ B : ℝ, 1 ≤ B ∧ ∀ x ∈ s ∩ K, ρ x ≤ B) →
    (∀ m : ℕ, ∀ x ∈ Ω, ∃ t, IsOpen t ∧ x ∈ t ∧ ∃ ξ, U.LocalExpansion (s ∩ t) ρ J ξ m) →
    ∃ ξ, U.SmoothExpansion Ω s ρ J ξ ∧
      ∀ η, (∀ x ∈ s, U.PointSolution (η x) (J x)) → Set.EqOn η ξ s

end Langlands.Stabilization.Local.Archimedean
