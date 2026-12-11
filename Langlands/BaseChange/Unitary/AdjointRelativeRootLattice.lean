import Langlands.BaseChange.Unitary.SimilitudeUnitaryIrreducibility

/-! # Relative roots of an adjoint unramified group span its character lattice -/

noncomputable section

open AlgebraicGeometry CategoryTheory Filter MeasureTheory Topology
open Langlands.GroupScheme
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.BaseChange.Unitary.PrincipalSeries

universe u

variable {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k]
variable {G : Type u} [Group G] [TopologicalSpace G]
variable {B : BorelData G} {T : TorusCoordinates B} (R : RootData T)

/-- For an adjoint group, the positive nonmultipliable roots and the halves of the
multipliable-kind roots generate the lattice of integral functionals on the coordinate
lattice. -/
def AdjointRelativeRootLattice (M : RationalBorelModel k B) (_ : RationalRootModel M R) :
    Prop :=
  IsAdjoint M.group →
    AddSubgroup.closure {a : T.Lattice →+ ℤ | (∃ i, a = R.root i) ∨
      ∃ i f, R.kind i = .multipliable f ∧ 2 • a = R.root i} = ⊤

end Langlands.BaseChange.Unitary.PrincipalSeries
