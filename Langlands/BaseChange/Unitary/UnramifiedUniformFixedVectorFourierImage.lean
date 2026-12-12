import Langlands.BaseChange.Unitary.UnramifiedUniformNormalization

/-! # Operators on fixed vectors that commute with the normalized self-intertwiners -/

noncomputable section

namespace Langlands.BaseChange.Unitary.PrincipalSeries

universe u

variable {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k]
variable {G : Type u} [Group G] [TopologicalSpace G]
variable {B : BorelData G} {T : TorusCoordinates B} (R : RootData T)
variable [IsTopologicalGroup G] [LocallyCompactSpace G]

/-- At a unitary unramified character, on the vectors fixed by an open subgroup of the level,
every linear operator that preserves them and commutes there with the uniformly normalized
self-intertwiners of the stabilizer agrees with the action of an element of the group
algebra. -/
def UnramifiedUniformFixedVectorFourierImage (M : RationalBorelModel k B)
    (_ : RationalRootModel M R) : Prop :=
  ∀ χ : B.UnramifiedCharacter, χ.IsUnitary → ∀ A : B.W → Endomorphism χ,
    (∀ w ∈ χ.stabilizer, IsUniformlyNormalizedSelfIntertwiner R χ w (A w)) →
    ∀ H : OpenSubgroup G, (H : Subgroup G) ≤ B.level.subgroup →
    ∀ L : B.principalSeries χ →ₗ[ℂ] B.principalSeries χ,
      (∀ v ∈ fixedVectors (B.principalSeries χ).representation (H : Subgroup G),
        L v ∈ fixedVectors (B.principalSeries χ).representation (H : Subgroup G)) →
      (∀ w ∈ χ.stabilizer,
        ∀ v ∈ fixedVectors (B.principalSeries χ).representation (H : Subgroup G),
          L (A w v) = A w (L v)) →
      ∃ c : MonoidAlgebra ℂ G,
        ∀ v ∈ fixedVectors (B.principalSeries χ).representation (H : Subgroup G),
          (B.principalSeries χ).representation.asAlgebraHom c v = L v

end Langlands.BaseChange.Unitary.PrincipalSeries
