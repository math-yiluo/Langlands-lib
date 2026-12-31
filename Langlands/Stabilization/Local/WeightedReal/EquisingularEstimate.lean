import Langlands.Stabilization.Local.WeightedReal.EquisingularLimit

/-! # Absolute estimates and convergence at real equisingular elements -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Filter Topology
open Langlands.GroupScheme Langlands.Endoscopy Langlands.Analysis Langlands.GMFamily
open Langlands.QuotientIntegration SimultaneousTransfer
open scoped CategoryTheory.MonObj Manifold SimultaneousTransfer.PointInstances Transfer.Archimedean

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

/-- Uniform absolute estimates, continuity of each perturbed integral and the
specialization of both perturbation sums for zero correction vectors. -/
def EquisingularEstimateStatement
    {G M : GroupScheme (Spec (CommRingCat.of ℝ))} {θ : G ≅ G} {τ : M ≅ M}
    {D : LeviChart θ τ} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Finset E} {a : Submodule ℝ E} [MeasurableSpace E] [BorelSpace E]
    (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [ChartedSpace V (rationalPoints G)]
    (X : RealJData D R a) (w : rationalPoints G →* ℂˣ) (p : rationalPoints M)
    (he : Equisingular D (X.C p)) (dg : Measure (rationalPoints G)) (dh : Measure (X.neutral p))
    [dg.IsHaarMeasure] [dh.IsHaarMeasure] : Prop :=
  let m := (X.measures p).orbit dg dh
  Continuous (fun x => (w x : ℂ)) → (∀ x, ‖(w x : ℂ)‖ = 1) →
    PerturbedOrbitDomination X w p m.ν ∧
    (∀ K : Set (rationalPoints G), IsCompact K → ∃ c : ℝ, 0 ≤ c ∧
      ∀ᶠ H in 𝓝 (0 : a), ∀ (L : leviSpaces R a) (f : rationalPoints G → ℂ) (b : ℝ),
        Continuous f → tsupport f ⊆ K → (∀ x, ‖f x‖ ≤ b) →
        Integrable (X.density w p f H L) m.ν ∧
        (∫ q, ‖X.density w p f H L q‖ ∂m.ν) ≤ c * b) ∧
    ∀ f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G),
      let J := equisingularJ X.A volume (X.C p) he m w f
      Integrable (equisingularDensity X.A volume (X.C p) w f.val) m.ν ∧
      (∀ L : leviSpaces R a, ContinuousAt (fun H => X.perturbedJ w p dg dh f H L) 0) ∧
      ((X.correction p).original = 0 → (X.correction p).modified = 0 →
        Tendsto (X.arthurSum w p dg dh f) (𝓝 0) (𝓝 J) ∧
        Tendsto (X.mwSum w p dg dh f) (𝓝 0) (𝓝 J) ∧
        arthurJ X w p dg dh f = J ∧ weightedJ X w p dg dh f = J)

#check EquisingularEstimateStatement

end Langlands.Stabilization.Local.WeightedReal
