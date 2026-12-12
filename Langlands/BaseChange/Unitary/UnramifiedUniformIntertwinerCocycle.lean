import Langlands.BaseChange.Unitary.UnramifiedUniformNormalization

/-! # The cocycle relation for normalized self-intertwiners -/

noncomputable section

namespace Langlands.BaseChange.Unitary.PrincipalSeries

universe u

variable {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k]
variable {G : Type u} [Group G] [TopologicalSpace G]
variable {B : BorelData G} {T : TorusCoordinates B} (R : RootData T)
variable [IsTopologicalGroup G] [LocallyCompactSpace G]

/-- At a unitary unramified character, the self-intertwiners normalized along every admissible
deformation satisfy the cocycle relation on the stabilizer: the one for a product `w * v` is
the composite of those for `w` and `v`. -/
def UnramifiedUniformSelfIntertwinerCocycle (M : RationalBorelModel k B)
    (_ : RationalRootModel M R) : Prop :=
  ∀ χ : B.UnramifiedCharacter, χ.IsUnitary → ∀ w ∈ χ.stabilizer, ∀ v ∈ χ.stabilizer,
    ∀ A A' A'' : Endomorphism χ, IsUniformlyNormalizedSelfIntertwiner R χ w A →
      IsUniformlyNormalizedSelfIntertwiner R χ v A' →
      IsUniformlyNormalizedSelfIntertwiner R χ (w * v) A'' →
      A'' = A.comp A'

end Langlands.BaseChange.Unitary.PrincipalSeries
