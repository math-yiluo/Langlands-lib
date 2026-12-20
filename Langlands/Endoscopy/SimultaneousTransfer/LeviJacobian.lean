import Langlands.Endoscopy.SimultaneousTransfer.LeviJacobianReduction
import Langlands.Endoscopy.SimultaneousTransfer.RadicalChart
import Langlands.GroupScheme.Unipotent.ExponentialCoordinates

/-!
# The twisted commutator Jacobian on the unipotent radical

`LeviJacobianStatement`: for Levi coordinates over a nonarchimedean local field of
characteristic zero, the square of the root of the chart is the modulus character, and at
toral points the twisted commutator map on the rational unipotent radical has Jacobian
`|det (1 - Ad(y)⁻¹)|` on the radical Lie algebra.

The unipotent radical is unipotent of finite type over a field of characteristic zero, so its
rational points carry exponential coordinates
(`Langlands.GroupScheme.Unipotent.exists_expCoordinates`). Transported to the chart subgroup by
`LeviCoordinates.expCoordinates_of_rational`, they are the coordinates required by the
reduction `leviJacobian_of_expCoordinates`.
-/

open CategoryTheory AlgebraicGeometry

namespace Langlands.Endoscopy.SimultaneousTransfer

open Langlands.GroupScheme
open scoped PointInstances

universe u

/-- The rational points of the unipotent radical of Levi coordinates carry exponential
coordinates. -/
theorem LeviCoordinates.expCoordinates {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
    {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom] {α : G ≅ G} {β : M ≅ M}
    (L : LeviCoordinates α β) : L.ExpCoordinates := by
  have : IsAffine L.U.X.left := isAffine_of_isAffineHom L.U.X.hom
  obtain ⟨d, e, E, h0, hneg, ha, hW⟩ :=
    Unipotent.exists_expCoordinates (U := L.U) L.unipotent.1.isUnipotent
  exact L.expCoordinates_of_rational e E h0 hneg (fun y x => ha (L.action y).hom x)
    (fun y x => ha (L.action y).inv x) fun y => hW (L.action y)

/-- The Jacobian of the twisted commutator map on the unipotent radical. -/
theorem leviJacobian : LeviJacobianStatement.{u} := by
  apply leviJacobian_of_expCoordinates
  intro F _ _ _ _ _ G M _ _ _ _ α β L
  exact L.expCoordinates

end Langlands.Endoscopy.SimultaneousTransfer
