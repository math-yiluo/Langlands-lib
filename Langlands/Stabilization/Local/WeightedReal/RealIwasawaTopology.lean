import Langlands.Stabilization.Local.WeightedReal.Equisingular

/-! # Iwasawa topology and continuity of real heights -/

noncomputable section

open CategoryTheory AlgebraicGeometry Topology
open Langlands.GroupScheme Langlands.Endoscopy Langlands.GMFamily SimultaneousTransfer
open scoped CategoryTheory.MonObj SimultaneousTransfer.PointInstances Transfer.Archimedean

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- The real Iwasawa product map is a proper quotient map. The projected
Levi logarithm and the resulting parabolic height are continuous. -/
def RealIwasawaTopologyStatement
    {G M : GroupScheme (Spec (CommRingCat.of ℝ))} {θ : G ≅ G} {τ : M ≅ M}
    {D : LeviChart θ τ} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Finset E} {a : Submodule ℝ E}
    (A : RealParabolicHeights D R a) (S : ↥(parabolics R a))
    [IsAffine (A.par S).U.X.left] [LocallyOfFiniteType (A.par S).U.X.hom] : Prop :=
  let P := A.par S
  let i := rationalPoints.map (P.radical ≫ P.incl)
  let j := rationalPoints.map D.j
  let φ := fun t : (rationalPoints M × rationalPoints P.U) × A.K => j t.1.1 * i t.1.2 * t.2.val
  IsProperMap φ ∧ IsQuotientMap φ ∧ Continuous (fun m => A.project (logHeight m)) ∧
    Continuous (A.height S)

#check RealIwasawaTopologyStatement

end Langlands.Stabilization.Local.WeightedReal
