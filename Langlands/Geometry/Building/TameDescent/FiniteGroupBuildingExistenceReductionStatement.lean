import Langlands.Geometry.Building.TameDescent.FiniteGroupBuildingExistenceStatement
import Langlands.Geometry.Building.TameDescent.ThetaFixedApartmentStatement
import Langlands.Geometry.Building.TameDescent.ThetaFixedPointTorusStatement

/-!
# The fixed-point map from fixed apartments and fixed tori

`FiniteGroupBuildingExistenceReductionStatement`: the description of the fixed apartment of a
maximal split torus of `G = (H^Θ)^0` (`ThetaFixedApartmentStatement`, KP 12.1.4, 12.4.1 and
12.4.6) and the fact that every `Θ`-fixed point is fixed by the bounded part of a conjugate
of that torus (`ThetaFixedPointTorusStatement`, KP 12.2.4 and 12.3.1) imply the existence of
the fixed-point map, `FiniteGroupBuildingExistenceStatement` (KP Theorem 12.7.1(1) over `K`).
-/

universe u

namespace Langlands.Geometry.Building

/-- **Reduction of the existence of the fixed-point map.** If the points fixed by `Θ` and by
the bounded part of a maximal split torus of `G` form a normalizer-equivariant affine copy of
its apartment, and every `Θ`-fixed point is fixed by the bounded part of a `G(K)`-conjugate
of that torus, then the fixed-point map of KP Theorem 12.7.1(1) exists over `K = F^ur`. -/
def FiniteGroupBuildingExistenceReductionStatement : Prop :=
  ThetaFixedApartmentStatement.{u} → ThetaFixedPointTorusStatement.{u} →
    FiniteGroupBuildingExistenceStatement.{u}

end Langlands.Geometry.Building
