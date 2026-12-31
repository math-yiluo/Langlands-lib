import Langlands.Stabilization.Local.WeightedReal.RealOrbitalScaling

/-! # Reduction of the real orbital pairing to the element laws -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory TensorProduct
open Langlands.GroupScheme Langlands.Endoscopy Langlands.Analysis
open Langlands.AlgebraicGeometry.PointTopology Langlands.HarmonicAnalysis
open SimultaneousTransfer
open scoped CategoryTheory.MonObj Manifold SimultaneousTransfer.PointInstances
  Transfer.Archimedean Topology

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace realPointsLocallyCompact

variable {G M : GroupScheme (Spec (CommRingCat.of ℝ))} {θ : G ≅ G} {τ : M ≅ M}
  {D : LeviChart θ τ}

set_option maxHeartbeats 1000000 in
/-- For a continuous character unitary on the Levi, the orbital integrals defining
`D_orb` converge. On the MW generators including the Levi discriminant root,
the element laws give the unique pairing of V.1.3. -/
def RealPairingReductionStatement [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] [IsAffineHom G.X.hom] [IsAffineHom M.X.hom]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Finset E} {a : Submodule ℝ E} (X : RealJData D R a) [MeasurableSpace E]
    [BorelSpace E] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [ChartedSpace V (rationalPoints G)] {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [ChartedSpace W (rationalPoints M)]
    [IsManifold 𝓘(ℝ, W) ((⊤ : ℕ∞) : WithTop ℕ∞) (rationalPoints M)]
    (w : rationalPoints G →* ℂˣ) : Prop :=
  Continuous (fun x => (w x : ℂ)) →
    (∀ m, ‖(leviCharacter D w m : ℂ)‖ = 1) →
    ElementLaws V X w →
    ∃ hint : ∀ (t : OrbitalDatum X.neutral) (f : ManifoldTestFunction 𝓘(ℝ, W) (rationalPoints M)),
      Integrable (weightedOrbit (rationalTwist τ) t.point (X.neutral_le t.point)
        (leviCharacter D w) f) t.orbit.ν,
      let O := orbitalForm (rationalTwist τ) X.neutral X.neutral_le (leviCharacter D w)
        (manifoldTestFunctions 𝓘(ℝ, W) (rationalPoints M)).subtype hint
    ∃! Φ : orbitalSpan O ⊗[ℂ] HaarLine.Dual (rationalPoints M) →ₗ[ℂ]
        (ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G) ⊗[ℂ]
          HaarLine.Mes (rationalPoints G) →ₗ[ℂ] ℂ),
      ∀ (t : OrbitalDatum X.neutral) (dg : Measure (rationalPoints G)) [dg.IsHaarMeasure]
        (f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G)),
        Φ (mwOrbitalGenerator τ (N := X.neutral) O t ⊗ₜ HaarLine.dualVec _ t.dg) (f ⊗ₜ HaarLine.vec _ dg) =
          weightedJ (V := V) X w t.point dg t.orbit.dh f

#check RealPairingReductionStatement

end Langlands.Stabilization.Local.WeightedReal
