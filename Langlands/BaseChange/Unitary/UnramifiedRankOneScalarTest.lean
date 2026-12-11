import Langlands.BaseChange.Unitary.SimilitudeUnitaryIrreducibility

/-! # The rank-one scalar test for normalized self-intertwiners -/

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
variable [IsTopologicalGroup G] [LocallyCompactSpace G]

/-- For a root reflection in the stabilizer of a unitary unramified character, the normalized
self-intertwiner is a scalar exactly when the rank-one parameter passes `RankOneScalar`. -/
def UnramifiedRankOneScalarTest (M : RationalBorelModel k B)
    (_ : RationalRootModel M R) : Prop :=
  ∀ χ : B.UnramifiedCharacter, χ.IsUnitary → ∀ i, R.reflection i ∈ χ.stabilizer →
    ∀ A : Endomorphism χ, IsNormalizedSelfIntertwiner R χ (R.reflection i) A →
      ((∃ z : ℂ, A = z • Representation.IntertwiningMap.id _) ↔ RankOneScalar R χ i)

end Langlands.BaseChange.Unitary.PrincipalSeries
