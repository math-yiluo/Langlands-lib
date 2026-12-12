import Langlands.BaseChange.Unitary.SimilitudeUnitaryIrreducibility

noncomputable section

open MeasureTheory Filter Topology

namespace Langlands.BaseChange.Unitary.PrincipalSeries

universe u

variable {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k]
variable {G : Type u} [Group G] [TopologicalSpace G]
variable {B : BorelData G} {T : TorusCoordinates B} (R : RootData T)
variable [IsTopologicalGroup G] [LocallyCompactSpace G]

/-- Any unramified character is a pointwise limit of characters at which every
intertwiner to a given Weyl translate is unique up to scalar. -/
def UnramifiedGenericMultiplicityOne (M : RationalBorelModel k B)
    (_ : RationalRootModel M R) : Prop :=
  ∀ χ : B.UnramifiedCharacter, ∃ ξ : ℕ → B.UnramifiedCharacter,
    (∀ t, Tendsto (fun j => ((ξ j).toMonoidHom t : ℂ)) atTop (𝓝 (χ.toMonoidHom t : ℂ))) ∧
    ∀ (j : ℕ) (w : B.W) (ψ : B.UnramifiedCharacter), ψ.toMonoidHom = (ξ j).weylCharacter w →
      ∀ A A' : (B.principalSeries (ξ j)).representation.IntertwiningMap
          (B.principalSeries ψ).representation,
        A ≠ 0 → ∃ z : ℂ, A' = z • A

end Langlands.BaseChange.Unitary.PrincipalSeries
