import Langlands.BaseChange.Unitary.UnramifiedBorelIwasawa
import Langlands.BaseChange.Unitary.UnramifiedGenericMultiplicityOne
import Langlands.BaseChange.Unitary.UnramifiedHyperspecialChamber
import Langlands.BaseChange.Unitary.UnramifiedIntertwiningGroupoid

namespace Langlands.BaseChange.Unitary.PrincipalSeries

universe u

variable {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k]
variable {G : Type u} [Group G] [TopologicalSpace G]
variable {B : BorelData G} {T : TorusCoordinates B} (R : RootData T)
variable [IsTopologicalGroup G] [LocallyCompactSpace G]

/-- Extension of the spherical composition law to unitary parameters by continuity. -/
def UnramifiedIntertwiningGroupoidReduction (M : RationalBorelModel k B)
    (RM : RationalRootModel M R) : Prop :=
  UnramifiedBorelIwasawaDecomposition M → UnramifiedHyperspecialChamber R M RM →
  UnramifiedGenericMultiplicityOne R M RM → UnramifiedPolynomialIntertwining R M RM →
  UnramifiedIntertwiningGroupoid R M RM

end Langlands.BaseChange.Unitary.PrincipalSeries
