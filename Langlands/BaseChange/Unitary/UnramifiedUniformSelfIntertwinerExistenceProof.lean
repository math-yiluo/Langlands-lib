import Langlands.BaseChange.Unitary.UnramifiedIntertwiningGroupoidProof

namespace Langlands.BaseChange.Unitary.PrincipalSeries

universe u

variable {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k]
variable {G : Type u} [Group G] [TopologicalSpace G]
variable {B : BorelData G} {T : TorusCoordinates B} (R : RootData T)
variable [IsTopologicalGroup G] [LocallyCompactSpace G]
variable (M : RationalBorelModel k B) (RM : RationalRootModel M R)

theorem unramifiedUniformSelfIntertwinerExistence :
    UnramifiedUniformSelfIntertwinerExistence R M RM :=
  unramifiedUniformSelfIntertwinerExistence_of_groupoid
    (unramifiedBorelIwasawaDecomposition M) (unramifiedHyperspecialChamber R M RM)
    (unramifiedIntertwiningGroupoid R M RM)

end Langlands.BaseChange.Unitary.PrincipalSeries
