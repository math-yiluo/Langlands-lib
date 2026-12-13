import Langlands.BaseChange.Unitary.UnramifiedBorelIwasawaProof
import Langlands.BaseChange.Unitary.UnramifiedGenericMultiplicityOneProof
import Langlands.BaseChange.Unitary.UnramifiedHyperspecialChamberProof
import Langlands.BaseChange.Unitary.UnramifiedIntertwiningGroupoidReductionProof
import Langlands.BaseChange.Unitary.UnramifiedPolynomialFromBalls

namespace Langlands.BaseChange.Unitary.PrincipalSeries

universe u

variable {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k]
variable {G : Type u} [Group G] [TopologicalSpace G]
variable {B : BorelData G} {T : TorusCoordinates B} (R : RootData T)
variable [IsTopologicalGroup G] [LocallyCompactSpace G]
variable (M : RationalBorelModel k B) (RM : RationalRootModel M R)

theorem unramifiedIntertwiningGroupoid :
    UnramifiedIntertwiningGroupoid R M RM :=
  unramifiedIntertwiningGroupoidReduction R M RM
    (unramifiedBorelIwasawaDecomposition M)
    (unramifiedHyperspecialChamber R M RM) (unramifiedGenericMultiplicityOne R M RM)
    (unramifiedPolynomialIntertwining R M RM)

end Langlands.BaseChange.Unitary.PrincipalSeries
