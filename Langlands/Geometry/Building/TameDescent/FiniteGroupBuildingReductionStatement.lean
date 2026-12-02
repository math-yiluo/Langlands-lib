import Langlands.Geometry.Building.TameDescent.FiniteGroupBuildingExistenceStatement
import Langlands.Geometry.Building.Kottwitz.UnramifiedZeroPointsMapStatement

/-!
# KP Theorem 12.7.1(1), (3) from existence and functoriality of `G(K)^0`

`FiniteGroupBuildingReductionStatement`: the existence of the fixed-point map
(`FiniteGroupBuildingExistenceStatement`) and the functoriality of the subgroups `G(K)^0`
(`UnramifiedZeroPointsMapStatement`) imply `FiniteGroupBuildingStatement`, KP
Theorem 12.7.1(1), (3) with uniqueness over the maximal unramified extension.
-/

universe u

namespace Langlands.Geometry.Building

/-- **Reduction of KP Theorem 12.7.1(1), (3).** If a fixed-point map exists in the setting of
KP Theorem 12.7.1 over `K = F^ur` and homomorphisms of `K`-groups map `G(K)^0` into `H(K)^0`,
then the fixed-point map is unique and matches the parahoric subgroups. -/
def FiniteGroupBuildingReductionStatement : Prop :=
  FiniteGroupBuildingExistenceStatement.{u} → UnramifiedZeroPointsMapStatement.{u} →
    FiniteGroupBuildingStatement.{u}

end Langlands.Geometry.Building
