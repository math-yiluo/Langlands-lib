import Langlands.BaseChange.Unitary.UnramifiedBorelIwasawa
import Langlands.BaseChange.Unitary.UnramifiedHyperspecialChamber
import Langlands.BaseChange.Unitary.UnramifiedIntertwiningGroupoid
import Langlands.BaseChange.Unitary.UnramifiedUniformFixedVectorFourierImage

/-! # Reduction of the fixed-vector Fourier image to polynomial intertwiners -/

namespace Langlands.BaseChange.Unitary.PrincipalSeries

universe u

variable {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k]
variable {G : Type u} [Group G] [TopologicalSpace G]
variable {B : BorelData G} {T : TorusCoordinates B} (R : RootData T)
variable [IsTopologicalGroup G] [LocallyCompactSpace G]

/-- The compact picture, polynomial standard operators and the unitary
intertwining groupoid suffice for interpolation on each fixed space. -/
def UnramifiedUniformFixedVectorFourierImageReduction (M : RationalBorelModel k B)
    (RM : RationalRootModel M R) : Prop :=
  UnramifiedBorelIwasawaDecomposition M → UnramifiedHyperspecialChamber R M RM →
  UnramifiedPolynomialIntertwining R M RM → UnramifiedIntertwiningGroupoid R M RM →
  UnramifiedUniformFixedVectorFourierImage R M RM

end Langlands.BaseChange.Unitary.PrincipalSeries
