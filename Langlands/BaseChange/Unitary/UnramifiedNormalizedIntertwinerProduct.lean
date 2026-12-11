import Langlands.BaseChange.Unitary.SimilitudeUnitaryIrreducibility

/-! # Products of normalized self-intertwiners -/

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

/-- At a unitary unramified character, the normalized self-intertwiner of a product of two
stabilizer elements is a nonzero multiple of the composite of their normalized
self-intertwiners. -/
def UnramifiedNormalizedSelfIntertwinerProduct (M : RationalBorelModel k B)
    (_ : RationalRootModel M R) : Prop :=
  ∀ χ : B.UnramifiedCharacter, χ.IsUnitary → ∀ w ∈ χ.stabilizer, ∀ v ∈ χ.stabilizer,
    ∀ A A' A'' : Endomorphism χ, IsNormalizedSelfIntertwiner R χ w A →
      IsNormalizedSelfIntertwiner R χ v A' → IsNormalizedSelfIntertwiner R χ (w * v) A'' →
      ∃ z : ℂˣ, A'' = (z : ℂ) • A.comp A'

end Langlands.BaseChange.Unitary.PrincipalSeries
