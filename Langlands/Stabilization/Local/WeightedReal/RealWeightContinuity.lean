import Langlands.Stabilization.Local.WeightedReal.FaceIntegral

/-! # Continuity of the real Levi and face weights -/

noncomputable section

open CategoryTheory AlgebraicGeometry Topology
open Langlands.GroupScheme Langlands.Endoscopy Langlands.GMFamily SimultaneousTransfer
open scoped CategoryTheory.MonObj SimultaneousTransfer.PointInstances Transfer.Archimedean

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- Continuity in the conjugating element, for the hull volumes of all
larger Levi subgroups and for each original face weight. -/
def RealWeightContinuityStatement
    {G M : GroupScheme (Spec (CommRingCat.of ℝ))} {θ : G ≅ G} {τ : M ≅ M}
    {D : LeviChart θ τ} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine M.X.left]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Finset E} {a : Submodule ℝ E}
    [MeasurableSpace E] [BorelSpace E] (X : RealJData D R a) : Prop :=
  (∀ L : leviSpaces R a, Continuous (X.weight L)) ∧
  ∀ p H (Q : faces R a), Continuous (X.arthurFaceWeight p H Q.val)

#check RealWeightContinuityStatement

end Langlands.Stabilization.Local.WeightedReal
