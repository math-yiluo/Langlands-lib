import Langlands.BaseChange.Unitary.SimilitudeUnitaryIrreducibility

/-! # Finiteness of the relative Weyl group of a rational Borel model -/

noncomputable section

namespace Langlands.BaseChange.Unitary.PrincipalSeries

universe u

variable {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k]
variable {G : Type u} [Group G] [TopologicalSpace G]
variable {B : BorelData G} {T : TorusCoordinates B} (R : RootData T)

/-- For a rational Borel model with a rational root model, the Weyl group of the torus
points, their normalizer modulo their centralizer, is finite. -/
def RationalBorelModelWeylFinite (M : RationalBorelModel k B)
    (_ : RationalRootModel M R) : Prop :=
  Finite B.W

end Langlands.BaseChange.Unitary.PrincipalSeries
