import Langlands.BaseChange.Unitary.UnramifiedUniformNormalization

/-! # The normalized self-intertwiner of the identity Weyl element -/

noncomputable section

namespace Langlands.BaseChange.Unitary.PrincipalSeries

universe u

variable {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k]
variable {G : Type u} [Group G] [TopologicalSpace G]
variable {B : BorelData G} {T : TorusCoordinates B} (R : RootData T)
variable [IsTopologicalGroup G] [LocallyCompactSpace G]

/-- A self-intertwiner normalized along every admissible deformation for the identity element
of the Weyl group is the identity map. -/
def UnramifiedUniformSelfIntertwinerOne (M : RationalBorelModel k B)
    (_ : RationalRootModel M R) : Prop :=
  ∀ (χ : B.UnramifiedCharacter) (A : Endomorphism χ),
    IsUniformlyNormalizedSelfIntertwiner R χ 1 A →
      A = Representation.IntertwiningMap.id (B.principalSeries χ).representation

end Langlands.BaseChange.Unitary.PrincipalSeries
