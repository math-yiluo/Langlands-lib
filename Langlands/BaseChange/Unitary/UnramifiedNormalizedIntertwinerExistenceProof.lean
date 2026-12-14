import Langlands.BaseChange.Unitary.UnramifiedNormalizedIntertwinerReduction
import Langlands.BaseChange.Unitary.UnramifiedUniformSelfIntertwinerExistenceProof

namespace Langlands.BaseChange.Unitary.PrincipalSeries

universe u

variable {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k]
variable {G : Type u} [Group G] [TopologicalSpace G]
variable {B : BorelData G} {T : TorusCoordinates B} (R : RootData T)
variable [IsTopologicalGroup G] [LocallyCompactSpace G]
variable (M : RationalBorelModel k B) (RM : RationalRootModel M R)

/-- Existence of normalized self-intertwiners fixing standard spherical vectors. -/
theorem unramifiedNormalizedSelfIntertwinerExistence :
    UnramifiedNormalizedSelfIntertwinerExistence R M RM :=
  unramifiedNormalizedSelfIntertwinerExistence_of_uniform R M RM
    (unramifiedUniformSelfIntertwinerExistence R M RM)

end Langlands.BaseChange.Unitary.PrincipalSeries
