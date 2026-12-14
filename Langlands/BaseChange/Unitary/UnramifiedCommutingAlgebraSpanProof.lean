import Langlands.BaseChange.Unitary.UnramifiedNormalizedIntertwinerReduction
import Langlands.BaseChange.Unitary.UnramifiedBorelIwasawaProof
import Langlands.BaseChange.Unitary.UnramifiedUniformSelfIntertwinerExistenceProof
import Langlands.BaseChange.Unitary.UnramifiedUniformCommutingAlgebraSpanProof

namespace Langlands.BaseChange.Unitary.PrincipalSeries

universe u

variable {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k]
variable {G : Type u} [Group G] [TopologicalSpace G]
variable {B : BorelData G} {T : TorusCoordinates B} (R : RootData T)
variable [IsTopologicalGroup G] [LocallyCompactSpace G]
variable (M : RationalBorelModel k B) (RM : RationalRootModel M R)

/-- Normalized self-intertwiners indexed by the stabilizer span the commuting algebra. -/
theorem unramifiedUnitaryCommutingAlgebraSpan : UnramifiedUnitaryCommutingAlgebraSpan R M RM :=
  unramifiedUnitaryCommutingAlgebraSpan_of_uniform R M RM
    (unramifiedBorelIwasawaDecomposition M)
    (unramifiedUniformSelfIntertwinerExistence R M RM)
    (unramifiedUniformCommutingAlgebraSpan R M RM)

end Langlands.BaseChange.Unitary.PrincipalSeries
