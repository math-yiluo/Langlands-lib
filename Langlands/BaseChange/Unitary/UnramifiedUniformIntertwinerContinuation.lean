import Langlands.BaseChange.Unitary.UnramifiedUniformNormalization

/-! # Continuation of normalized intertwining integrals to unitary characters -/

noncomputable section

namespace Langlands.BaseChange.Unitary.PrincipalSeries

universe u

variable {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k]
variable {G : Type u} [Group G] [TopologicalSpace G]
variable {B : BorelData G} {T : TorusCoordinates B} (R : RootData T)
variable [IsTopologicalGroup G] [LocallyCompactSpace G]

/-- For a unitary unramified character and an element of its stabilizer, the intertwining
integral divided by its spherical scalar has one limit along every admissible radial
deformation into the convergence cone. The limit is a self-intertwiner fixing the standard
spherical vectors. -/
def UnramifiedUniformSelfIntertwinerExistence (M : RationalBorelModel k B)
    (_ : RationalRootModel M R) : Prop :=
  ∀ χ : B.UnramifiedCharacter, χ.IsUnitary → ∀ w ∈ χ.stabilizer,
    ∃ A : Endomorphism χ, IsUniformlyNormalizedSelfIntertwiner R χ w A ∧
      ∀ f, B.IsStandardSphericalVector χ f → A f = f

end Langlands.BaseChange.Unitary.PrincipalSeries
