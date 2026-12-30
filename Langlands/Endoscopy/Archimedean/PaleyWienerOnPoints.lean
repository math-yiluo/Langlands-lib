import Langlands.Endoscopy.Archimedean.InducedTraceFamily
import Langlands.Endoscopy.GeometricTransfer.ArchContinuousTransfer

/-! # Induced trace criterion on the archimedean invariant quotient -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.RealReductive
open scoped CategoryTheory.MonObj ContDiff Manifold Topology

namespace Langlands.Endoscopy.Archimedean

open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open SimultaneousTransfer Transfer.Archimedean GeometricTransfer.ArchIntegrals
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean
open OmegaRepresentation PW.Levi
open Langlands.Stabilization.Local.WeightedReal (AxisPoint)

universe u w k y l z

set_option maxHeartbeats 1000000 in
/-- For a finite choice of inducing data, the two algebraic assertions on
imaginary traces suffice for the topological isomorphism, and are necessary. -/
def PaleyWienerOnPointsStatement : Prop :=
  ∀ {F : Type u} [RCLike F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    {α : G ≅ G} (D : SourceData α) (M : Neutral D), (∀ g, ‖(D.ω g : ℂ)‖ = 1) →
    ∀ {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
      [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
      (R : RealReductiveGroup 𝔸 (rationalPoints G)), R.IsInnerType →
    letI := moduleNormedRing 𝔸
    letI := moduleNormedAlgebra 𝔸
    letI := R.expChartedSpace
    letI := R.lieGroup ∞
    let B := rationalTwist α
    let χ := (Units.coeHom ℂ).comp D.ω
    ∀ (h : SourceConverges D R.lieAlgebra) {L : Type l} [Finite L] {J : L → Type k}
      (C : ∀ a, LeviTraceData.{u,u,w,u,k,y} R B χ (J a)),
    let A := invariant D M R.lieAlgebra h
    let P := LeviTraceData.data C
    let V := tests R B →ₗ[ℂ] (AxisPoint P → ℂ)
    (∃! T : V, LeviTraceData.IsTraceFamily C D.dg T) ∧
    ∀ (T : V), LeviTraceData.IsTraceFamily C D.dg T →
    ∀ {W : Type z} [Group W] [Finite W] (ρ : W →* (Families P ≃L[ℂ] Families P)),
    let U := T.comp (fromChart R B 1).toLinearMap
    (∃! Φ : A.Q ≃L[ℂ] fixed P ρ, ∀ f, axisValues P ρ (Φ (A.proj f)) = U f) ↔
      LinearMap.ker U = A.tests.kernel ∧ LinearMap.range U = LinearMap.range (axisValues P ρ)

end Langlands.Endoscopy.Archimedean
