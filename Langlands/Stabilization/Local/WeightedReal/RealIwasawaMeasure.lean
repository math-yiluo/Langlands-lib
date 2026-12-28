import Langlands.Stabilization.Local.WeightedReal.Equisingular

/-! # Levi-first Iwasawa normalization of the radical measure -/

noncomputable section

open CategoryTheory AlgebraicGeometry Topology MeasureTheory
open Langlands.GroupScheme Langlands.Endoscopy Langlands.GMFamily SimultaneousTransfer
open scoped CategoryTheory.MonObj SimultaneousTransfer.PointInstances Transfer.Archimedean

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- For fixed ambient, Levi and compact Haar measures one can normalize
Haar measure on the unipotent radical to obtain the product formula. -/
def RealIwasawaMeasureStatement
    {G M : GroupScheme (Spec (CommRingCat.of ℝ))} {θ : G ≅ G} {τ : M ≅ M}
    {D : LeviChart θ τ} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Finset E} {a : Submodule ℝ E}
    (A : RealParabolicHeights D R a) (S : ↥(parabolics R a))
    [IsAffine (A.par S).U.X.left] [LocallyOfFiniteType (A.par S).U.X.hom]
    (dg : Measure (rationalPoints G)) [dg.IsHaarMeasure]
    (dM : Measure (rationalPoints M)) [dM.IsHaarMeasure]
    (dk : Measure A.K) [dk.IsHaarMeasure] : Prop :=
  let P := A.par S
  let i := rationalPoints.map (P.radical ≫ P.incl)
  let j := rationalPoints.map D.j
  ∃ du : Measure (rationalPoints P.U), du.IsHaarMeasure ∧
    dg = (dM.prod (du.prod dk)).map (fun t => j t.1 * (i t.2.1 * t.2.2.val))

#check RealIwasawaMeasureStatement

end Langlands.Stabilization.Local.WeightedReal
