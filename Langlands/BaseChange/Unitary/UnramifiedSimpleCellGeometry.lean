import Langlands.BaseChange.Unitary.SimilitudeUnitaryIrreducibility

/-! # The simple Bruhat cell -/

noncomputable section
open MeasureTheory Topology

namespace Langlands.BaseChange.Unitary.PrincipalSeries

universe u

variable {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k]
variable {G : Type u} [Group G] [TopologicalSpace G]
variable {B : BorelData G} {T : TorusCoordinates B} (R : RootData T)

/-- The nonidentity cell in a minimal enlargement of the Borel is parametrized by
its intertwining radical. Its union with the Borel is closed. -/
def UnramifiedSimpleCellGeometry [IsTopologicalGroup G] [LocallyCompactSpace G]
    (M : RationalBorelModel k B)
    (_ : RationalRootModel M R) : Prop :=
  ∀ i ∈ R.simple, ∀ n : B.WeylRepresentative, n.classOf = R.reflection i →
    let cell := fun p : B.borel.P × B.intertwiningRadical n =>
      (p.1 : G) * (n.element : G)⁻¹ * (p.2 : G)
    IsEmbedding cell ∧ Disjoint (B.borel.P : Set G) (Set.range cell) ∧
      IsClosed ((B.borel.P : Set G) ∪ Set.range cell)

end Langlands.BaseChange.Unitary.PrincipalSeries
