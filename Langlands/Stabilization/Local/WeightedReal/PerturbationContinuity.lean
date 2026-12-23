import Langlands.Stabilization.Local.WeightedReal.ElementLaws
import Langlands.Stabilization.Local.WeightedReal.AlmostCompact

/-! # Distribution estimates from convergence of real perturbation sums -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open Langlands.GroupScheme Langlands.Endoscopy Langlands.Analysis Langlands.GMFamily
open Langlands.QuotientIntegration SimultaneousTransfer
open scoped CategoryTheory.MonObj Manifold ContDiff SimultaneousTransfer.PointInstances
  Transfer.Archimedean Topology

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

/-- On the full smooth compact test space, pointwise convergence and eventual
integrability give finite derivative estimates on each fixed chart support. -/
def PerturbationContinuityStatement
    {G M : GroupScheme (Spec (CommRingCat.of ℝ))} {θ : G ≅ G} {τ : M ≅ M}
    {D : LeviChart θ τ} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine M.X.left]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Finset E} {a : Submodule ℝ E}
    (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [ChartedSpace V (rationalPoints G)] [IsManifold 𝓘(ℝ, V) ∞ (rationalPoints G)]
    [IsAffineHom G.X.hom] [MeasurableSpace E] [BorelSpace E]
    (X : RealJData D R a) (w : rationalPoints G →* ℂˣ) : Prop :=
  letI := Langlands.AlgebraicGeometry.PointTopology.rationalPoint_t2Space ℝ G
  letI := testTopology V (rationalPoints G)
  ∀ (p : rationalPoints M) (dg : Measure (rationalPoints G)) (dh : Measure (X.neutral p))
    [dg.IsHaarMeasure] [dh.IsHaarMeasure] (r : a → Finset E → StrongDual ℝ a → ℂ)
    (J : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G) → ℂ),
    (∀ f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G),
      (∀ᶠ u in regularApproach R a, ∀ L : leviSpaces R a,
        Integrable (X.density w p f.val u L) ((X.measures p).orbit dg dh).ν) ∧
      Tendsto (X.perturbationSum w p dg dh f r) (regularApproach R a) (𝓝 (J f))) →
    Continuous J ∧ ∃ D' : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G) →ₗ[ℂ] ℂ,
      (∀ f, D' f = J f) ∧ ManifoldTestFunction.IsDistribution D'

#check PerturbationContinuityStatement

end Langlands.Stabilization.Local.WeightedReal
