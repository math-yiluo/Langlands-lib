import Langlands.Stabilization.Local.WeightedReal.OrbitalIntegral

/-! # Change of measures and representatives in the modified real integral -/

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

/-- Eventual absolute integrability and convergence of the modified sum. -/
def ModifiedConvergence (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [ChartedSpace V (rationalPoints G)] [IsAffineHom G.X.hom]
    [MeasurableSpace E] [BorelSpace E] (X : RealJData D R a) (w : rationalPoints G →* ℂˣ) : Prop :=
  ∀ (p : rationalPoints M) (dg : Measure (rationalPoints G)) (dh : Measure (X.neutral p))
    [dg.IsHaarMeasure] [dh.IsHaarMeasure] (f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G)),
    (∀ᶠ H in regularApproach R a, ∀ L : leviSpaces R a,
      Integrable (X.density w p f.val H L) ((X.measures p).orbit dg dh).ν) ∧
    Tendsto (X.mwSum w p dg dh f) (regularApproach R a) (𝓝 (weightedJ X w p dg dh f))

/-- The four laws used for descent in the Haar and orbital variables. -/
def ElementLaws (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [ChartedSpace V (rationalPoints G)] [IsAffineHom G.X.hom] [LocallyOfFiniteType M.X.hom]
    [MeasurableSpace E] [BorelSpace E] (X : RealJData D R a) (w : rationalPoints G →* ℂˣ) : Prop :=
  (∀ (p : rationalPoints M) (dg : Measure (rationalPoints G)) (dh : Measure (X.neutral p))
    [dg.IsHaarMeasure] [dh.IsHaarMeasure],
    IsLinearMap ℂ (weightedJ (V := V) X w p dg dh)) ∧
  (∀ (p : rationalPoints M) (dg dg' : Measure (rationalPoints G)) (dh dh' : Measure (X.neutral p))
    [dg.IsHaarMeasure] [dg'.IsHaarMeasure] [dh.IsHaarMeasure] [dh'.IsHaarMeasure]
    (f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G)),
    weightedJ X w p dg' dh' f = ((haarScalarFactor dg' dg : ℂ) / haarScalarFactor dh' dh) *
      weightedJ X w p dg dh f) ∧
  (∀ (p y : rationalPoints M) (e : X.neutral p ≃ₜ* X.neutral ((rationalTwist τ).conj y p)),
    (∀ z, (e z).val = y⁻¹ * z.val * y) →
    ∀ (dg : Measure (rationalPoints G)) (dh : Measure (X.neutral p))
      (dh' : Measure (X.neutral ((rationalTwist τ).conj y p)))
      [dg.IsHaarMeasure] [dh.IsHaarMeasure] [dh'.IsHaarMeasure], MeasurePreserving e dh dh' →
      ∀ f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G),
        weightedJ X w ((rationalTwist τ).conj y p) dg dh' f =
          (((w (rationalPoints.map D.j y))⁻¹ : ℂˣ) : ℂ) * weightedJ X w p dg dh f) ∧
  (∀ (p : rationalPoints M) (dg : Measure (rationalPoints G)) (dh : Measure (X.neutral p))
    [dg.IsHaarMeasure] [dh.IsHaarMeasure],
    ¬ (rationalTwist τ).centralizer p ≤ (w.comp (rationalPoints.map D.j)).ker →
    ∀ f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G), weightedJ X w p dg dh f = 0)

/-- Derive the four laws from the analytic inputs and class invariance of
modified root vectors. No unitarity on the character is needed. -/
def ElementLawsStatement (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [ChartedSpace V (rationalPoints G)] [IsAffineHom G.X.hom] [LocallyOfFiniteType M.X.hom]
    [MeasurableSpace E] [BorelSpace E] (X : RealJData D R a) (w : rationalPoints G →* ℂˣ) : Prop :=
  ModifiedConvergence V X w →
  (∀ p y, (X.correction ((rationalTwist τ).conj y p)).modified = (X.correction p).modified) →
  ElementLaws V X w

#check ElementLawsStatement

end Langlands.Stabilization.Local.WeightedReal
