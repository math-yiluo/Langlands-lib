import Langlands.Stabilization.Local.WeightedReal.FaceChart
import Langlands.Stabilization.Local.WeightedReal.PerturbationContinuity

/-! # Convergence from reduction of the real face integrals -/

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

/-- Finite geometric reduction on each compact support implies the two regular
limits, their density formulas, compact estimates and test continuity. -/
def ChartConvergenceStatement
    {G M : GroupScheme (Spec (CommRingCat.of ℝ))} {θ : G ≅ G} {τ : M ≅ M}
    {D : LeviChart θ τ} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine M.X.left]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Finset E} {a : Submodule ℝ E} (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [ChartedSpace V (rationalPoints G)]
    [IsManifold 𝓘(ℝ, V) ∞ (rationalPoints G)] [IsAffineHom G.X.hom]
    [MeasurableSpace E] [BorelSpace E] (X : RealJData D R a) (w : rationalPoints G →* ℂˣ)
    (p : rationalPoints M) (dg : Measure (rationalPoints G)) (dh : Measure (X.neutral p))
    [dg.IsHaarMeasure] [dh.IsHaarMeasure] : Prop :=
  letI := Langlands.AlgebraicGeometry.PointTopology.rationalPoint_t2Space ℝ G
  letI := testTopology V (rationalPoints G)
  let A := X.correction p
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
    ∀ f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G), tsupport f.val ⊆ K → ∀ Q,
      X.arthurFaceIntegral w p dg dh f Q =ᶠ[regularApproach R a]
        fun H => ∑ j, (C Q j).integral f.val H) →
  let J := arthurJ (V := V) X w p dg dh
  let J' := weightedJ (V := V) X w p dg dh
  let Q₀ : faces R a := ⟨∅, mem_faces_iff.mpr ⟨0, zero_mem _, by simp [posSet]⟩⟩
  let r := correctionFamily a (A.modified - A.original) (residualBase I 0)
  (∀ f, Tendsto (X.arthurSum w p dg dh f) (regularApproach R a) (𝓝 (J f)) ∧
    Tendsto (X.mwSum w p dg dh f) (regularApproach R a) (𝓝 (J' f))) ∧
  Continuous J ∧ Continuous J' ∧ IsLinearMap ℂ J ∧ IsLinearMap ℂ J' ∧
  ∀ K : Set (rationalPoints G), IsCompact K →
    ∃ (N : faces R a → ℕ) (C : ∀ Q, Fin (N Q) → FaceChart X p)
      (v : ∀ Q j, (C Q j).V × (C Q j).T → ℂ),
      (∀ Q j, Integrable (v Q j) (C Q j).measure) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G), tsupport f.val ⊆ K →
        let L := fun Q => ∑ j, ∫ u, v Q j u * f.val ((C Q j).limitPoint u) ∂(C Q j).measure
        J f = L Q₀ ∧ J' f = ∑ Q : faces R a, comparisonPrime R a r Q.val * L Q ∧
        ∀ b : ℝ, 0 ≤ b → (∀ x ∈ K, ‖f.val x‖ ≤ b) → ‖J f‖ + ‖J' f‖ ≤ B * b

#check ChartConvergenceStatement

end Langlands.Stabilization.Local.WeightedReal
