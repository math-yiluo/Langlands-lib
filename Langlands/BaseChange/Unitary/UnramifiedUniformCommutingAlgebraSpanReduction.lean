import Langlands.BaseChange.Unitary.UnramifiedUniformCommutingAlgebraSpan
import Langlands.BaseChange.Unitary.UnramifiedUniformIntertwinerCocycle
import Langlands.BaseChange.Unitary.UnramifiedUniformFixedVectorFourierImage
import Langlands.BaseChange.Unitary.UnramifiedUniformSelfIntertwinerOne
import Langlands.BaseChange.Unitary.RationalBorelModelWeylFinite

/-! # Harish-Chandra's commuting algebra theorem from the Fourier image on fixed vectors -/

noncomputable section

namespace Langlands.BaseChange.Unitary.PrincipalSeries

universe u

variable {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k]
variable {G : Type u} [Group G] [TopologicalSpace G]
variable {B : BorelData G} {T : TorusCoordinates B} (R : RootData T)
variable [IsTopologicalGroup G] [LocallyCompactSpace G]

/-- The commuting algebra theorem for unitary unramified principal series follows from the
cocycle relation, the Fourier image on fixed vectors, the finiteness of the Weyl group and the
normalization of the identity element. -/
def UnramifiedUniformCommutingAlgebraSpanReduction (M : RationalBorelModel k B)
    (RM : RationalRootModel M R) : Prop :=
  UnramifiedUniformSelfIntertwinerCocycle R M RM →
    UnramifiedUniformFixedVectorFourierImage R M RM →
    RationalBorelModelWeylFinite R M RM →
    UnramifiedUniformSelfIntertwinerOne R M RM →
    UnramifiedUniformCommutingAlgebraSpan R M RM

end Langlands.BaseChange.Unitary.PrincipalSeries
