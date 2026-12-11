import Langlands.BaseChange.Unitary.SimilitudeUnitaryIrreducibility

/-! # Adjoint models of unramified groups with induced centre -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme

namespace Langlands.BaseChange.Unitary.PrincipalSeries

universe u

variable {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k]
variable {G : Type u} [Group G] [TopologicalSpace G] {B : BorelData G}

/-- An unramified group with induced centre has an adjoint comparison with a rational Borel
model of its adjoint group, and that adjoint model carries rational root coordinates. -/
def InducedCenterAdjointModelExistence (M : RationalBorelModel k B) : Prop :=
  M.HasInducedCenter →
    ∃ (A : Type u) (_ : Group A) (_ : TopologicalSpace A) (_ : IsTopologicalGroup A)
      (_ : LocallyCompactSpace A) (BA : BorelData A) (MA : RationalBorelModel k BA)
      (TA : TorusCoordinates BA) (RA : RootData TA),
      Nonempty (AdjointComparison M MA) ∧ Nonempty (RationalRootModel MA RA)

end Langlands.BaseChange.Unitary.PrincipalSeries
