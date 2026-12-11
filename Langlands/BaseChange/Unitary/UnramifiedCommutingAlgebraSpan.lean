import Langlands.BaseChange.Unitary.SimilitudeUnitaryIrreducibility

/-! # Normalized self-intertwiners span the commuting algebra -/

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

/-- Harish-Chandra's commuting algebra theorem for unitary unramified principal series: the
normalized self-intertwiners of the stabilizer elements span the equivariant endomorphisms. -/
def UnramifiedUnitaryCommutingAlgebraSpan (M : RationalBorelModel k B)
    (_ : RationalRootModel M R) : Prop :=
  ∀ χ : B.UnramifiedCharacter, χ.IsUnitary → ∀ A : B.W → Endomorphism χ,
    (∀ w ∈ χ.stabilizer, IsNormalizedSelfIntertwiner R χ w (A w)) →
      Submodule.span ℂ (A '' χ.stabilizer) = ⊤

end Langlands.BaseChange.Unitary.PrincipalSeries
