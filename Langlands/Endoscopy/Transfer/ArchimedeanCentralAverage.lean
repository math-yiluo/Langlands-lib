import Langlands.Endoscopy.Transfer.Archimedean

/-! # Central averaging for smooth auxiliary tests -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ContDiff Manifold
namespace Langlands.Endoscopy.Transfer.Archimedean
open Langlands.Analysis Langlands.GroupScheme SimultaneousTransfer
open scoped SimultaneousTransfer.PointInstances

universe u

/-- Smooth tests of compact projected support and prescribed inverse central
character are precisely the central averages of compactly supported smooth
tests. They also admit bumps over arbitrarily small open sets downstairs. -/
def CentralAverageStatement : Prop :=
  ∀ {F : Type u} [RCLike F] (H J : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine H.X.left] [IsAffine J.X.left]
    [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
    (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [ChartedSpace W (rationalPoints J)] [LieGroup 𝓘(ℝ, W) ∞ (rationalPoints J)]
    (θ : H ≅ H) (φ : J ≅ J) (E : Auxiliary θ φ) (S : StableData E)
    (dc : Measure (rationalPoints E.C.toGrp)) [dc.IsHaarMeasure],
    ∃ A : ManifoldTestFunction 𝓘(ℝ, W) (rationalPoints J) →ₗ[ℂ] auxiliaryTests S W,
      (∀ f y, (A f).val y =
        ∫ c, (S.χ c : ℂ) * f.val (E.includeCenter c * y) ∂dc) ∧
      Function.Surjective A ∧
      ∀ (p : rationalPoints J) (U : Set (rationalPoints H)), IsOpen U → E.project p ∈ U →
        ∃ g : auxiliaryTests S W, g.val p = 1 ∧ Function.support g.val ⊆ E.project ⁻¹' U

end Langlands.Endoscopy.Transfer.Archimedean
