import Langlands.BaseChange.Unitary.UnramifiedNormalizedIntertwinerReduction
import Langlands.BaseChange.Unitary.UnramifiedBorelIwasawaProof
import Langlands.BaseChange.Unitary.UnramifiedUniformSelfIntertwinerExistenceProof
import Langlands.BaseChange.Unitary.UnramifiedUniformRankOneScalarTestProof

namespace Langlands.BaseChange.Unitary.PrincipalSeries

universe u

variable {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k]
variable {G : Type u} [Group G] [TopologicalSpace G]
variable {B : BorelData G} {T : TorusCoordinates B} (R : RootData T)
variable [IsTopologicalGroup G] [LocallyCompactSpace G]
variable (M : RationalBorelModel k B) (RM : RationalRootModel M R)

/-- The rank-one parameter detects scalar normalized self-intertwiners for reflections. -/
theorem unramifiedRankOneScalarTest : UnramifiedRankOneScalarTest R M RM :=
  unramifiedRankOneScalarTest_of_uniform R M RM
    (unramifiedBorelIwasawaDecomposition M)
    (unramifiedUniformSelfIntertwinerExistence R M RM)
    (unramifiedUniformRankOneScalarTest R M RM)

end Langlands.BaseChange.Unitary.PrincipalSeries
