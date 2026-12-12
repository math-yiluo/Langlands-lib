import Langlands.BaseChange.Unitary.SimilitudeUnitaryIrreducibility

/-! # The simple Bruhat cell -/

noncomputable section
open MeasureTheory Topology

namespace Langlands.BaseChange.Unitary.PrincipalSeries

universe u

variable {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k]
variable {G : Type u} [Group G] [TopologicalSpace G]
variable {B : BorelData G} {T : TorusCoordinates B} (R : RootData T)
variable [IsTopologicalGroup G] [LocallyCompactSpace G]

/-- On sections vanishing at the identity the simple intertwining integral is
absolutely convergent and a finite linear combination of character evaluations. -/
def UnramifiedSimpleCellIntegral (M : RationalBorelModel k B)
    (_ : RationalRootModel M R) : Prop :=
  ∀ i ∈ R.simple, ∀ n : B.WeylRepresentative, n.classOf = R.reflection i →
    let U := B.intertwiningRadical n
    letI : MeasurableSpace U := _root_.borel U
    letI : BorelSpace U := ⟨rfl⟩
    haveI : LocallyCompactSpace U := (B.isClosed_intertwiningRadical n).locallyCompactSpace
    let du := BorelData.compactOpenHaar
      (BorelData.restrictLevel B.level U (B.isClosed_intertwiningRadical n))
    ∀ F : B.level.subgroup → ℂ, IsLocallyConstant F → F 1 = 0 →
      ∃ (m : ℕ) (a : Fin m → ℂ) (t : Fin m → B.borel.M),
        ∀ (χ : B.UnramifiedCharacter) (f : B.principalSeries χ),
          (∀ κ : B.level.subgroup, B.eval χ f κ = F κ) →
          let integrand := fun x : U => B.eval χ f ((n.element : G)⁻¹ * x)
          Integrable integrand du ∧ (∫ x, integrand x ∂du) =
            ∑ j, a j * (χ.toMonoidHom (t j) : ℂ)

end Langlands.BaseChange.Unitary.PrincipalSeries
