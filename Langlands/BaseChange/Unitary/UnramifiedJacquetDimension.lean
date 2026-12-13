import Langlands.BaseChange.Unitary.SimilitudeUnitaryIrreducibility

/-! # Dimension bound for the Jacquet module of unramified principal series -/

namespace Langlands.BaseChange.Unitary.PrincipalSeries

universe u

variable {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k]
variable {G : Type u} [Group G] [TopologicalSpace G]
variable {B : BorelData G} {T : TorusCoordinates B} (R : RootData T)
variable [IsTopologicalGroup G] [LocallyCompactSpace G]

/-- The unipotent coinvariants of any unramified principal series are finite
dimensional, of dimension at most the order of the relative Weyl group. -/
def UnramifiedJacquetDimension (M : RationalBorelModel k B)
    (_ : RationalRootModel M R) : Prop :=
  ∀ χ : B.UnramifiedCharacter,
    let V := Jacquet.Localization.Coinvariants (B.principalSeries χ).representation B.borel.U 1
    Module.Finite ℂ V ∧ Module.finrank ℂ V ≤ Nat.card B.W

end Langlands.BaseChange.Unitary.PrincipalSeries
