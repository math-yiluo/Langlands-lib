import Langlands.Stabilization.Local.WeightedReal.FaceChart

/-! # The measure formula at the limiting fiber of a real face chart -/

noncomputable section

open CategoryTheory AlgebraicGeometry Classical MeasureTheory Filter
open Langlands.GroupScheme Langlands.Endoscopy Langlands.GMFamily
open Langlands.Stabilization.Local.Weighted
open scoped CategoryTheory.MonObj SimultaneousTransfer.PointInstances Transfer.Archimedean Topology

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- After reduction to the chart, a single integrable density on the limiting
fiber represents the regular limits for all continuous tests. -/
def FaceChartLimitStatement
    {G M : GroupScheme (Spec (CommRingCat.of ℝ))} {θ : G ≅ G} {τ : M ≅ M}
    {D : LeviChart θ τ} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine M.X.left]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Finset E} {a : Submodule ℝ E} {X : RealJData D R a} {p : rationalPoints M}
    (C : FaceChart X p) : Prop :=
  let A := X.correction p
  let T := (restrictedRoots a R).erase 0
  (∀ β : A.roots, ∃ t : ℝ, (A.tests β).coroot = t • β.val) →
  IndivisibleSystem A.roots (indivisibleRoots A.roots) →
  IndivisibleSystem A.realRoots (indivisibleRoots A.realRoots) →
  IndivisibleSystem T (indivisibleRoots T) →
  ∃ v : C.V × C.T → ℂ, Integrable v C.measure ∧
    ∀ f : rationalPoints G → ℂ, Continuous f →
      (∀ H : C.domain, H.val ∈ regularHeights T →
        Integrable (fun u => C.density H u * f (C.point H u)) C.measure) ∧
      Integrable (fun u => v u * f (C.limitPoint u)) C.measure ∧
      Tendsto (C.integral f) (regularApproach R a)
        (𝓝 (∫ u, v u * f (C.limitPoint u) ∂C.measure)) ∧
      ∀ B : ℝ, (∀ᵐ u ∂C.measure, ‖f (C.limitPoint u)‖ ≤ B) →
        ‖∫ u, v u * f (C.limitPoint u) ∂C.measure‖ ≤ (∫ u, ‖v u‖ ∂C.measure) * B

#check FaceChartLimitStatement

end Langlands.Stabilization.Local.WeightedReal
