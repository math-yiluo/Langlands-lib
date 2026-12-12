import Langlands.BaseChange.Unitary.UnramifiedUniformNormalization

/-! # Harish-Chandra's commuting algebra theorem for unitary unramified principal series -/

noncomputable section

namespace Langlands.BaseChange.Unitary.PrincipalSeries

universe u

variable {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k]
variable {G : Type u} [Group G] [TopologicalSpace G]
variable {B : BorelData G} {T : TorusCoordinates B} (R : RootData T)
variable [IsTopologicalGroup G] [LocallyCompactSpace G]

/-- Harish-Chandra's commuting algebra theorem for unitary unramified principal series: the
self-intertwiners of the stabilizer elements, normalized along every admissible deformation,
span the equivariant endomorphisms. -/
def UnramifiedUniformCommutingAlgebraSpan (M : RationalBorelModel k B)
    (_ : RationalRootModel M R) : Prop :=
  ∀ χ : B.UnramifiedCharacter, χ.IsUnitary → ∀ A : B.W → Endomorphism χ,
    (∀ w ∈ χ.stabilizer, IsUniformlyNormalizedSelfIntertwiner R χ w (A w)) →
      Submodule.span ℂ (A '' χ.stabilizer) = ⊤

end Langlands.BaseChange.Unitary.PrincipalSeries
