import Langlands.BaseChange.Unitary.UnramifiedUniformNormalization

/-! # The rank-one scalar test for uniformly normalized self-intertwiners -/

noncomputable section

namespace Langlands.BaseChange.Unitary.PrincipalSeries

universe u

variable {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k]
variable {G : Type u} [Group G] [TopologicalSpace G]
variable {B : BorelData G} {T : TorusCoordinates B} (R : RootData T)
variable [IsTopologicalGroup G] [LocallyCompactSpace G]

/-- For a root reflection in the stabilizer of a unitary unramified character, the
self-intertwiner normalized along every admissible deformation is a scalar exactly when the
rank-one parameter passes `RankOneScalar`. -/
def UnramifiedUniformRankOneScalarTest (M : RationalBorelModel k B)
    (_ : RationalRootModel M R) : Prop :=
  ∀ χ : B.UnramifiedCharacter, χ.IsUnitary → ∀ i, R.reflection i ∈ χ.stabilizer →
    ∀ A : Endomorphism χ, IsUniformlyNormalizedSelfIntertwiner R χ (R.reflection i) A →
      ((∃ z : ℂ, A = z • Representation.IntertwiningMap.id _) ↔ RankOneScalar R χ i)

end Langlands.BaseChange.Unitary.PrincipalSeries
