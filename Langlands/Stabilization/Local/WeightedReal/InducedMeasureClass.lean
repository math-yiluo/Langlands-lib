import Langlands.Stabilization.Local.WeightedReal.FaceChart
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-! # Invariance and measure class of the induced orbital limit -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Filter Classical
open Langlands.GroupScheme Langlands.Endoscopy Langlands.Analysis Langlands.GMFamily
open Langlands.QuotientIntegration Langlands.Stabilization.Local.Weighted SimultaneousTransfer
open scoped CategoryTheory.MonObj Manifold ContDiff SimultaneousTransfer.PointInstances
  Transfer.Archimedean Topology

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

/-- Arthur's unweighted limit determines a twisted invariant measure. Its
null sets are Haar null on the contributing rational orbits. Domination for
regular unweighted coordinate pieces passes to the limiting image measures. -/
def InducedMeasureClassStatement
    {G M : GroupScheme (Spec (CommRingCat.of ℝ))} {θ : G ≅ G} {τ : M ≅ M}
    {D : LeviChart θ τ} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine M.X.left]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Finset E} {a : Submodule ℝ E} [IsAffineHom G.X.hom]
    (X : RealJData D R a) (p : rationalPoints M)
    (dg : Measure (rationalPoints G)) (dh : Measure (X.neutral p))
    [dg.IsHaarMeasure] [dh.IsHaarMeasure] (dm : Measure (rationalPoints G)) [dm.Regular]
    {J : Type} [Fintype J] (z : J → rationalPoints G) : Prop :=
  let B := rationalTwist θ
  let m := (X.measures p).orbit dg dh
  let F := fun (f : CompactlySupportedContinuousMap (rationalPoints G) ℝ) (H : a) =>
    weightedOrbit B (D.point (X.exp H * p)) (X.perturbation_le p H) 1 (fun x => (f x : ℂ))
  let I := fun f H => (realDiscriminantRoot θ (D.point (X.exp H * p)) : ℂ) *
    ∫ q, F f H q ∂m.ν
  let O := fun i => Set.range fun g => B.conj g (z i)
  (∀ f, (∀ᶠ H in regularApproach R a, Integrable (F f H) m.ν) ∧
    Tendsto (I f) (regularApproach R a) (𝓝 ((∫ x, f x ∂dm : ℝ) : ℂ))) →
  (∀ᵐ x ∂dm, ∃ i, x ∈ O i) →
  (∀ g, MeasurePreserving (B.conj g) dm dm) ∧
  (∀ s : Set (rationalPoints G), MeasurableSet s → (dm s = 0 ↔
    ∀ i, dm (O i) ≠ 0 → ∀ᵐ g ∂dg, B.conj g (z i) ∉ s)) ∧
  ∀ (C : FaceChart X p) (c : ℝ), 0 ≤ c →
    (∀ f : CompactlySupportedContinuousMap (rationalPoints G) ℝ, (∀ x, 0 ≤ f x) →
      ∀ᶠ H in regularApproach R a,
      ∀ hH : H ∈ C.domain, (∫ u, f (C.point ⟨H,hH⟩ u) ∂C.measure) ≤ c * (I f H).re) →
    C.measure.map C.limitPoint ≤ ENNReal.ofReal c • dm

#check InducedMeasureClassStatement

end Langlands.Stabilization.Local.WeightedReal
