import Langlands.Stabilization.Local.WeightedReal.Equisingular

/-! # Moving discriminants and the real parabolic Jacobian -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.Endoscopy SimultaneousTransfer
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- Discriminant comparison for a twisted Levi point with no fixed Lie vector
on the radical. The Levi action itself may have a nontrivial unipotent part. -/
def RealLeviDiscriminantStatement
    {G M : GroupScheme (Spec (CommRingCat.of ℝ))} {θ : G ≅ G} {τ : M ≅ M}
    {D : LeviChart θ τ} [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffineHom M.X.hom] [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
    (P : RealParabolic D) [IsAffineHom P.U.X.hom] [LocallyOfFiniteType P.U.X.hom]
    (y : rationalPoints M) (α : P.U ≅ P.U) : Prop :=
  let A := Lie.targetMapLinear α.hom ℝ
  let d := (LinearMap.id - Lie.targetMapLinear α.inv ℝ).det
  α.hom ≫ P.radical ≫ P.incl = (P.radical ≫ P.incl) ≫ (adjointAt θ (D.point y)).hom →
  d ≠ 0 →
  realDiscriminantRoot θ (D.point y) =
    realDiscriminantRoot τ y * Real.sqrt |A.det| * |d|

#check RealLeviDiscriminantStatement

end Langlands.Stabilization.Local.WeightedReal
