import Langlands.Stabilization.Local.WeightedReal.FaceIntegral

/-! # Comparing the perturbed integrals on the centralizer quotient -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Classical Filter
open Langlands.GroupScheme Langlands.Endoscopy Langlands.Analysis Langlands.GMFamily
open Langlands.QuotientIntegration Langlands.Stabilization.Local.Weighted
open SimultaneousTransfer
open scoped CategoryTheory.MonObj Manifold SimultaneousTransfer.PointInstances
  Transfer.Archimedean Topology

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

/-- Transfer the limits of the original face integrals to both perturbation sums,
with the residual comparison coefficients at zero. -/
def FaceComparisonStatement
    {G M : GroupScheme (Spec (CommRingCat.of ℝ))} {θ : G ≅ G} {τ : M ≅ M}
    {D : LeviChart θ τ} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine M.X.left]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Finset E} {a : Submodule ℝ E} (X : RealJData D R a) [MeasurableSpace E] [BorelSpace E]
    [IsAffineHom G.X.hom] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [ChartedSpace V (rationalPoints G)] (w : rationalPoints G →* ℂˣ) (p : rationalPoints M)
    (dg : Measure (rationalPoints G)) (dh : Measure (X.neutral p)) [dg.IsHaarMeasure]
    [dh.IsHaarMeasure] (f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G)) : Prop :=
  let C := X.correction p
  let T := (restrictedRoots a R).erase 0
  let I := indivisibleRoots T
  X.IsHeightCompatible →
  (∀ β : C.roots, ∃ t : ℝ, (C.tests β).coroot = t • β.val) →
  IndivisibleSystem C.roots (indivisibleRoots C.roots) →
  IndivisibleSystem C.realRoots (indivisibleRoots C.realRoots) →
  IndivisibleSystem T I →
  (∀ᶠ H in regularApproach R a,
    (∀ L : leviSpaces R a, Integrable (X.density w p f.val H L) ((X.measures p).orbit dg dh).ν) ∧
    (∀ Q : faces R a, Integrable (X.arthurFaceDensity w p f.val H Q) ((X.measures p).orbit dg dh).ν)) →
  let Q₀ : faces R a := ⟨∅, mem_faces_iff.mpr ⟨0, zero_mem _, by simp [posSet]⟩⟩
  let F := X.arthurFaceIntegral w p dg dh f
  let d := C.modified - C.original
  let c := fun H => correctionFamily a d (expRootBase H)
  let r := correctionFamily a d (residualBase I 0)
  (∀ᶠ H in regularApproach R a, X.arthurSum w p dg dh f H = F Q₀ H ∧
    X.mwSum w p dg dh f H = ∑ Q : faces R a, comparisonPrime R a (c H) Q.val * F Q H) ∧
  ∀ J : faces R a → ℂ, (∀ Q, Tendsto (F Q) (regularApproach R a) (𝓝 (J Q))) →
    let z := ∑ Q : faces R a, comparisonPrime R a r Q.val * J Q
    Tendsto (X.arthurSum w p dg dh f) (regularApproach R a) (𝓝 (J Q₀)) ∧
    arthurJ X w p dg dh f = J Q₀ ∧
    Tendsto (X.mwSum w p dg dh f) (regularApproach R a) (𝓝 z) ∧
    weightedJ X w p dg dh f = z

#check FaceComparisonStatement

end Langlands.Stabilization.Local.WeightedReal
