import Langlands.BaseChange.Unitary.UnramifiedSimpleRootBalls
import Langlands.BaseChange.Unitary.UnramifiedRootModuli
import Langlands.BaseChange.Unitary.UnramifiedRadicalDecomposition
import Langlands.BaseChange.Unitary.PrincipalSeriesSphericalVector

/-! # Simple radical geometry from the integral balls -/

namespace Langlands.BaseChange.Unitary.PrincipalSeries

universe u

/-- The level and volume data determine the integral retraction and the conjugation moduli. -/
def UnramifiedSimpleRootGeometry {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
    [IsNonarchimedeanLocalField k] {G : Type u} [Group G] [TopologicalSpace G]
    {B : BorelData G} {T : TorusCoordinates B} (R : RootData T)
    [NonarchimedeanGroup G] [LocallyCompactSpace G]
    (M : RationalBorelModel k B) (D : RationalRootModel M R) : Prop :=
  B.IsIwasawa → UnramifiedSimpleRootBalls R M D →
    UnramifiedRadicalDecomposition R M D ∧ UnramifiedRootModuli R M D

end Langlands.BaseChange.Unitary.PrincipalSeries
