import Langlands.BaseChange.Unitary.UnramifiedNormalizedIntertwinerReduction
import Langlands.BaseChange.Unitary.UnramifiedUniformSelfIntertwinerExistenceProof
import Langlands.BaseChange.Unitary.UnramifiedBorelIwasawaProof
import Langlands.BaseChange.Unitary.UnramifiedUniformSelfIntertwinerCocycleProof

namespace Langlands.BaseChange.Unitary.PrincipalSeries

universe u

variable {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k]
variable {G : Type u} [Group G] [TopologicalSpace G]
variable {B : BorelData G} {T : TorusCoordinates B} (R : RootData T)
variable [IsTopologicalGroup G] [LocallyCompactSpace G]
variable (M : RationalBorelModel k B) (RM : RationalRootModel M R)

/-- Projective multiplication of normalized self-intertwiners. -/
theorem unramifiedNormalizedSelfIntertwinerProduct :
    UnramifiedNormalizedSelfIntertwinerProduct R M RM :=
  unramifiedNormalizedSelfIntertwinerProduct_of_uniform R M RM
    (unramifiedBorelIwasawaDecomposition M)
    (unramifiedUniformSelfIntertwinerExistence R M RM)
    (unramifiedUniformSelfIntertwinerCocycle R M RM)

end Langlands.BaseChange.Unitary.PrincipalSeries
