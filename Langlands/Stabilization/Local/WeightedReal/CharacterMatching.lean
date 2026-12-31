import Langlands.Stabilization.Local.WeightedReal.RealNormCharacter
import Langlands.Stabilization.Local.WeightedReal.RealMultiplier
import Langlands.Endoscopy.Transfer.ArchimedeanConstantTerm

/-! # Character covariance of real matching equations -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.GroupScheme Langlands.Endoscopy
open SimultaneousTransfer Transfer.Archimedean
open scoped CategoryTheory.MonObj Manifold ContDiff
  SimultaneousTransfer.PointInstances Transfer.Archimedean

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- Test-function form of the multiplier comparison used for MW V.2.1 (8).
The identities hold for every weighting of the matching pairs. -/
def CharacterMatchingStatement : Prop :=
  ∀ (X : SmoothGroup ℝ) (Y : SmoothTarget ℝ) (N : NormData X.α Y.θ)
    (χ : rationalPoints X.G →* ℂˣ), IsGeometricMultiplier X.α χ →
  ∃ (ψ : rationalPoints Y.J.G →* ℂˣ) (c : ℂˣ)
    (hm : ContMDiff 𝓘(ℝ, X.V) 𝓘(ℝ, ℂ) ∞ (fun p => (χ p : ℂ)))
    (hk : ContMDiff 𝓘(ℝ, Y.J.V) 𝓘(ℝ, ℂ) ∞ (fun y => (ψ y : ℂ)))
    (A : Module.End ℂ Y.tests),
    IsGeometricMultiplier Y.J.α ψ ∧ (∀ z, ψ (Y.E.includeCenter z) = 1) ∧
    (∀ y p, N.Related (Y.E.project y) p → χ p = ψ y * c) ∧
    (∀ g y, (A g).val y = (ψ y : ℂ) * g.val y) ∧
    (∀ (dc : Measure (rationalPoints Y.E.C.toGrp)) (f : Y.J.tests) (g : Y.tests),
      (∀ y, g.val y = ∫ z, (Y.S.χ z : ℂ) * f.val (Y.E.includeCenter z * y) ∂dc) →
      ∀ y, (A g).val y = ∫ z, (Y.S.χ z : ℂ) *
        (smoothTestMul Y.J.V hk f).val (Y.E.includeCenter z * y) ∂dc) ∧
    (∀ (δ : Regular Y.J.α) (T : StableRepresentatives Y.J.α δ) (g : Y.tests),
      stableOrbitalIntegral Y.S δ T (A g) = (ψ δ.val : ℂ) * stableOrbitalIntegral Y.S δ T g) ∧
    ∀ (D : SourceData X.α) (b : N.Pairs Y.E → ℂˣ) (f : X.tests),
      (∀ (δ : Regular Y.J.α) (R : N.Representatives Y.E δ),
        transferSum N D b δ R (smoothTestMul X.V hm f) =
          (ψ δ.val : ℂ) * (c : ℂ) * transferSum N D b δ R f) ∧
      ∀ g : Y.tests, Matches N D Y.S b f g ↔
        Matches N D Y.S b (smoothTestMul X.V hm f) ((c : ℂ) • A g)

#check CharacterMatchingStatement

end Langlands.Stabilization.Local.WeightedReal
