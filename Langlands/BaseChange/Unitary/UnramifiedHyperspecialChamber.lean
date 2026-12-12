import Langlands.BaseChange.Unitary.SimilitudeUnitaryIrreducibility

noncomputable section

open MeasureTheory Filter Topology

namespace Langlands.BaseChange.Unitary.PrincipalSeries

universe u

variable {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k]
variable {G : Type u} [Group G] [TopologicalSpace G]
variable {B : BorelData G} {T : TorusCoordinates B} (R : RootData T)

/-- The torus projection preserves the integral level, the Weyl classes have integral
representatives, and the chamber for the positive coroots has an interior direction. -/
def UnramifiedHyperspecialChamber [IsTopologicalGroup G] [LocallyCompactSpace G]
    (M : RationalBorelModel k B)
    (_ : RationalRootModel M R) : Prop :=
  (∀ p : B.borel.P, (p : G) ∈ B.level.subgroup →
    (B.borel.projection p : G) ∈ B.level.subgroup) ∧
  Function.Surjective (BorelData.WeylRepresentative.classOf (B := B)) ∧
  ∃ ν : T.Lattice →+ ℝ, ∀ i, 0 < ν (R.coroot i)

end Langlands.BaseChange.Unitary.PrincipalSeries
