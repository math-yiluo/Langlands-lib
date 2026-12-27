import Langlands.Stabilization.Local.WeightedReal.ChartConvergence
import Langlands.Stabilization.Local.WeightedReal.InducedMeasureClass
import Langlands.Stabilization.Local.WeightedReal.OrbitalDensity
import Langlands.Stabilization.Local.WeightedReal.OrbitalImageDensity

/-! # Densities for both real weighted limits on the induced orbits -/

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

/-- From the unweighted limit, finite orbit cover and regular coordinate formulas,
obtain densities for the two weighted limits and their almost compact extensions. -/
def InducedOrbitalDensityStatement
    {G M : GroupScheme (Spec (CommRingCat.of ℝ))} {θ : G ≅ G} {τ : M ≅ M}
    {D : LeviChart θ τ} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine M.X.left]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Finset E} {a : Submodule ℝ E} (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [ChartedSpace V (rationalPoints G)]
    [IsManifold 𝓘(ℝ, V) ∞ (rationalPoints G)] [IsAffineHom G.X.hom]
    [MeasurableSpace E] [BorelSpace E] (X : RealJData D R a) (w : rationalPoints G →* ℂˣ)
    (p : rationalPoints M) (dg : Measure (rationalPoints G)) (dh : Measure (X.neutral p))
    [dg.IsHaarMeasure] [dh.IsHaarMeasure] (dm : Measure (rationalPoints G)) [dm.Regular]
    {Z : Type} [Fintype Z] (z : Z → rationalPoints G) : Prop :=
  letI := Langlands.AlgebraicGeometry.PointTopology.rationalPoint_t2Space ℝ G
  let A := X.correction p
  let B := rationalTwist θ
  let m := (X.measures p).orbit dg dh
  let F := fun (f : CompactlySupportedContinuousMap (rationalPoints G) ℝ) (H : a) =>
    weightedOrbit B (D.point (X.exp H * p)) (X.perturbation_le p H) 1 (fun x => (f x : ℂ))
  let I₀ := fun f H => (realDiscriminantRoot θ (D.point (X.exp H * p)) : ℂ) *
    ∫ q, F f H q ∂m.ν
  let O := fun i => Set.range fun g => B.conj g (z i)
  (∀ f, (∀ᶠ H in regularApproach R a, Integrable (F f H) m.ν) ∧
    Tendsto (I₀ f) (regularApproach R a) (𝓝 ((∫ x, f x ∂dm : ℝ) : ℂ))) →
  (∀ᵐ x ∂dm, ∃ i, x ∈ O i) →
  let T := (restrictedRoots a R).erase 0
  let I := indivisibleRoots T
  X.IsHeightCompatible →
  (∀ β : A.roots, ∃ t : ℝ, (A.tests β).coroot = t • β.val) →
  IndivisibleSystem A.roots (indivisibleRoots A.roots) →
  IndivisibleSystem A.realRoots (indivisibleRoots A.realRoots) → IndivisibleSystem T I →
  (∀ f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G), ∀ᶠ H in regularApproach R a,
    (∀ L : leviSpaces R a, Integrable (X.density w p f.val H L) ((X.measures p).orbit dg dh).ν) ∧
    (∀ Q : faces R a, Integrable (X.arthurFaceDensity w p f.val H Q) ((X.measures p).orbit dg dh).ν)) →
  (∀ K : Set (rationalPoints G), IsCompact K → ∃ N : faces R a → ℕ,
    ∃ C : ∀ Q, Fin (N Q) → FaceChart X p,
    (∀ Q j, ∃ c : ℝ, 0 ≤ c ∧
      ∀ f : CompactlySupportedContinuousMap (rationalPoints G) ℝ, (∀ x, 0 ≤ f x) →
        ∀ᶠ H in regularApproach R a, ∀ hH : H ∈ (C Q j).domain,
          (∫ u, f ((C Q j).point ⟨H,hH⟩ u) ∂(C Q j).measure) ≤ c * (I₀ f H).re) ∧
    ∀ f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G), tsupport f.val ⊆ K → ∀ Q,
      X.arthurFaceIntegral w p dg dh f Q =ᶠ[regularApproach R a]
        fun H => ∑ j, (C Q j).integral f.val H) →
  ∀ J : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G) → ℂ,
    J = arthurJ (V := V) X w p dg dh ∨ J = weightedJ (V := V) X w p dg dh →
    ∃ v : rationalPoints G → ℂ,
      (∀ K, IsCompact K → IntegrableOn v K dm) ∧
      (∀ f, Integrable (fun x => v x * f.val x) dm ∧ J f = ∫ x, v x * f.val x ∂dm) ∧
      ∀ (U : Type) [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
        (Y : Type) [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
        [ChartedSpace U Y] [IsManifold 𝓘(ℝ, U) ∞ Y]
        (H : rationalPoints G → Y) (hH : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, U) ∞ H),
        (∀ g x, H (B.conj g x) = H x) →
        let y := H (D.point p)
        letI := almostCompactTopology V U H
        (∀ᵐ x ∂dm, H x = y) ∧
        (∃ b : ManifoldTestFunction 𝓘(ℝ, U) Y, ∀ᶠ t in 𝓝 y, b.val t = 1) ∧
        ∃ L : almostCompact V U H →ₗ[ℂ] ℂ, Continuous L ∧
          (∀ f, L (includeCompactTest V U hH f) = J f) ∧
          (∀ f, Integrable (fun x => v x * f.val x) dm ∧ L f = ∫ x, v x * f.val x ∂dm) ∧
          ∀ (b : ManifoldTestFunction 𝓘(ℝ, U) Y) (f : almostCompact V U H),
            J (cutoffFamily V U H f b) = b.val y * L f

#check InducedOrbitalDensityStatement

end Langlands.Stabilization.Local.WeightedReal
