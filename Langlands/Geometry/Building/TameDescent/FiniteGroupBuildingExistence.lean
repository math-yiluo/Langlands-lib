import Langlands.Geometry.Building.TameDescent.FiniteGroupBuildingExistenceReduction
import Langlands.Geometry.Building.TameDescent.ThetaFixedApartmentProof
import Langlands.Geometry.Building.TameDescent.ThetaFixedPointTorusProof

/-!
# Existence of the fixed-point map (KP Theorem 12.7.1(1))

`finiteGroupBuildingExistence` proves `FiniteGroupBuildingExistenceStatement`, the existence
part of KP Theorem 12.7.1(1) over the maximal unramified extension. It applies the reduction
`finiteGroupBuildingExistenceReduction` to its two premises: the description of the fixed
apartment of a maximal split torus of `G` (`thetaFixedApartment`) and the conjugate torus
fixing each `Θ`-fixed point (`thetaFixedPointTorus`).
-/

universe u

namespace Langlands.Geometry.Building

/-- **Existence of the fixed-point map (KP Theorem 12.7.1(1), over `K`).** -/
theorem finiteGroupBuildingExistence : FiniteGroupBuildingExistenceStatement.{u} :=
  finiteGroupBuildingExistenceReduction thetaFixedApartment thetaFixedPointTorus

end Langlands.Geometry.Building
