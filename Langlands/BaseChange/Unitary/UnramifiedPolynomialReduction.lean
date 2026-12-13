import Langlands.BaseChange.Unitary.UnramifiedSimpleRootBalls
import Langlands.BaseChange.Unitary.UnramifiedRootModuli
import Langlands.BaseChange.Unitary.UnramifiedRadicalDecomposition
import Langlands.BaseChange.Unitary.UnramifiedHyperspecialChamber
import Langlands.BaseChange.Unitary.UnramifiedPolynomialIntertwining

/-! # Geometric inputs for the polynomial intertwining family -/

namespace Langlands.BaseChange.Unitary.PrincipalSeries

universe u

/-- The compact chamber, simple heights, conjugation moduli and simple retractions
suffice for polynomial continuation. -/
def UnramifiedPolynomialReduction {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
    [IsNonarchimedeanLocalField k] {G : Type u} [Group G] [TopologicalSpace G]
    {B : BorelData G} {T : TorusCoordinates B} (R : RootData T)
    [NonarchimedeanGroup G] [LocallyCompactSpace G]
    (M : RationalBorelModel k B) (D : RationalRootModel M R) : Prop :=
  UnramifiedHyperspecialChamber R M D → UnramifiedSimpleRootBalls R M D →
  UnramifiedRootModuli R M D → UnramifiedRadicalDecomposition R M D →
  UnramifiedPolynomialIntertwining R M D

end Langlands.BaseChange.Unitary.PrincipalSeries
