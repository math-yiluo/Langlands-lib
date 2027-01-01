import Langlands.Stabilization.Local.WeightedReal.ElementLaws
import Langlands.Stabilization.Local.WeightedReal.RealCorrectionTransport

/-! # Choosing coherent real corrections along twisted Levi classes -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure Filter
open Langlands.GroupScheme Langlands.Endoscopy Langlands.Analysis Langlands.GMFamily
open Langlands.QuotientIntegration SimultaneousTransfer
open scoped CategoryTheory.MonObj Manifold ContDiff SimultaneousTransfer.PointInstances
  Transfer.Archimedean Topology

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

variable {G M : GroupScheme (Spec (CommRingCat.of ℝ))} {θ : G ≅ G} {τ : M ≅ M}
  {D : LeviChart θ τ} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine M.X.left]
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {a : Submodule ℝ E}

/-- Both correction systems can be transported from a representative of each class.
The two convergence questions then reduce separately to representatives. -/
def RealClassCorrectionsStatement (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [ChartedSpace V (rationalPoints G)] [IsAffineHom G.X.hom] [LocallyOfFiniteType M.X.hom]
    [MeasurableSpace E] [BorelSpace E] (X : RealJData D R a) (w : rationalPoints G →* ℂˣ) : Prop :=
  let B := rationalTwist τ
  (∀ p₀ : rationalPoints M, ∃ r y : rationalPoints M → rationalPoints M,
    r p₀ = p₀ ∧ (∀ p, B.conj (y p) (r p) = p) ∧ ∀ p x, r (B.conj x p) = r p) ∧
  ∀ (r y : rationalPoints M → rationalPoints M) (h : ∀ p, B.conj (y p) (r p) = p),
    (∀ p x, r (B.conj x p) = r p) →
    let Y := X.transportCorrections r y h
    (∀ p, (Y.correction p).original = (X.correction (r p)).original ∧
      (Y.correction p).modified = (X.correction (r p)).modified) ∧
    ((∀ p, r p = p → ∀ (dg : Measure (rationalPoints G)) (dh : Measure (X.neutral p))
        [dg.IsHaarMeasure] [dh.IsHaarMeasure] (f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G)),
        Tendsto (X.arthurSum w p dg dh f) (regularApproach R a) (𝓝 (arthurJ X w p dg dh f))) →
      ∀ p (dg : Measure (rationalPoints G)) (dh : Measure (Y.neutral p))
        [dg.IsHaarMeasure] [dh.IsHaarMeasure] (f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G)),
        Tendsto (Y.arthurSum w p dg dh f) (regularApproach R a) (𝓝 (arthurJ Y w p dg dh f))) ∧
    ((∀ p, r p = p → ∀ (dg : Measure (rationalPoints G)) (dh : Measure (X.neutral p))
        [dg.IsHaarMeasure] [dh.IsHaarMeasure] (f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G)),
        (∀ᶠ H in regularApproach R a, ∀ L : leviSpaces R a,
          Integrable (X.density w p f.val H L) ((X.measures p).orbit dg dh).ν) ∧
        Tendsto (X.mwSum w p dg dh f) (regularApproach R a) (𝓝 (weightedJ X w p dg dh f))) →
      ModifiedConvergence V Y w ∧ ElementLaws V Y w)

#check RealClassCorrectionsStatement

end Langlands.Stabilization.Local.WeightedReal
