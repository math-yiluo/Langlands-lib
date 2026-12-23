import Langlands.Stabilization.Local.WeightedReal.ElementLaws
import Langlands.Stabilization.Local.WeightedReal.RealInvariantQuotient

/-! # The ambient height in the real orbital formulas -/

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

/-- Height multiplication on the real Levi integral, the equisingular quotient
integral and both perturbation formulas, including passage to each existing limit. -/
def OrbitalHeightStatement
    {G M : GroupScheme (Spec (CommRingCat.of ℝ))} {θ : G ≅ G} {τ : M ≅ M}
    {D : LeviChart θ τ} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine M.X.left]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Finset E} {a : Submodule ℝ E} (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [ChartedSpace V (rationalPoints G)] [IsAffineHom G.X.hom]
    [MeasurableSpace E] [BorelSpace E] (X : RealJData D R a) (w : rationalPoints G →* ℂˣ)
    {n : ℕ} (χ : Fin n → {c : rationalCharacters G // characterRestrict θ.hom c = c})
    (v : Fin n → ℝ) : Prop :=
  let H := realHeight χ v
  Continuous H ∧ (∀ x u, H ((rationalTwist θ).conj x u) = H u) ∧
  ∀ (p : rationalPoints M) (b : (Fin n → ℝ) → ℂ), Continuous b →
    (∀ (i : X.neutral p ≤ (rationalTwist τ).centralizer p)
        (ν : Measure (LeftQuotient (X.neutral p))) (f : rationalPoints M → ℂ),
      let O := fun g => ∫ q, weightedOrbit (rationalTwist τ) p i
        (w.comp (rationalPoints.map D.j)) g q ∂ν
      O (fun y => b (H (D.point y)) * f y) = b (H (D.point p)) * O f) ∧
    ∀ (dg : Measure (rationalPoints G)) (dh : Measure (X.neutral p))
      [dg.IsHaarMeasure] [dh.IsHaarMeasure]
      (f g : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G)),
      (∀ x, g.val x = b (H x) * f.val x) →
      (∀ (e : Equisingular D (X.C p)) (m : OrbitMeasure dg (D.stabilizer (X.C p))),
        equisingularJ X.A volume (X.C p) e m w g =
          b (H (D.point p)) * equisingularJ X.A volume (X.C p) e m w f) ∧
      (∀ (r : a → Finset E → StrongDual ℝ a → ℂ) (u : a),
        X.perturbationSum w p dg dh g r u =
          b (H (D.point (X.exp u * p))) * X.perturbationSum w p dg dh f r u) ∧
      (Tendsto (X.arthurSum w p dg dh f) (regularApproach R a) (𝓝 (arthurJ X w p dg dh f)) →
        arthurJ X w p dg dh g = b (H (D.point p)) * arthurJ X w p dg dh f) ∧
      (Tendsto (X.mwSum w p dg dh f) (regularApproach R a) (𝓝 (weightedJ X w p dg dh f)) →
        weightedJ X w p dg dh g = b (H (D.point p)) * weightedJ X w p dg dh f)

#check OrbitalHeightStatement

end Langlands.Stabilization.Local.WeightedReal
