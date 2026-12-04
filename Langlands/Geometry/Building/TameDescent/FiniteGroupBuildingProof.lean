import Langlands.Geometry.Building.TameDescent.FiniteGroupBuildingReduction
import Langlands.Geometry.Building.TameDescent.FiniteGroupBuildingExistenceReduction
import Langlands.Geometry.Building.TameDescent.ThetaFixedApartmentProof
import Langlands.Geometry.Building.TameDescent.ThetaFixedPointTorusProof
import Langlands.Geometry.Building.Kottwitz.UnramifiedZeroPointsMapProof

/-! # The building of the fixed points of a finite group over the maximal unramified field

`finiteGroupBuilding` proves `FiniteGroupBuildingStatement`: Kaletha–Prasad, Theorem 12.7.1(1)
and (3), with the uniqueness of the fixed-point map, over the maximal unramified extension of a
nonarchimedean local field.
-/

universe u

namespace Langlands.Geometry.Building

/-- KP Theorem 12.7.1(1), (3) and uniqueness over `K = F^ur`. The fixed-point map comes from the
fixed apartment of a maximal split torus (`thetaFixedApartment`) and the fixation of each fixed
point by a bounded part of a maximal split torus (`thetaFixedPointTorus`), glued by
`finiteGroupBuildingExistenceReduction`. Then `finiteGroupBuildingReduction` derives the
parahoric equality from the functoriality of the zero subgroups (`unramifiedZeroPointsMap`), and
uniqueness from the properties of `MaximalUnramified.IsFixedPointEmbedding` alone. -/
theorem finiteGroupBuilding : FiniteGroupBuildingStatement.{u} :=
  finiteGroupBuildingReduction
    (finiteGroupBuildingExistenceReduction thetaFixedApartment thetaFixedPointTorus)
    unramifiedZeroPointsMap

end Langlands.Geometry.Building
