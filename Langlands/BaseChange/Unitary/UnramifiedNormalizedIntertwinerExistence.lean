import Langlands.BaseChange.Unitary.SimilitudeUnitaryIrreducibility

/-! # Normalized self-intertwiners of unitary unramified principal series -/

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

/-- For a unitary unramified character and an element of its stabilizer, Casselman's
intertwining integral divided by its spherical scalar has a limit along a real deformation
into the convergence cone. The limit is a self-intertwiner fixing the standard spherical
vector. -/
def UnramifiedNormalizedSelfIntertwinerExistence (M : RationalBorelModel k B)
    (_ : RationalRootModel M R) : Prop :=
  ∀ χ : B.UnramifiedCharacter, χ.IsUnitary → ∀ w ∈ χ.stabilizer,
    ∃ A : Endomorphism χ, IsNormalizedSelfIntertwiner R χ w A ∧
      ∀ f, B.IsStandardSphericalVector χ f → A f = f

end Langlands.BaseChange.Unitary.PrincipalSeries
