import Langlands.Correspondence.Laumon.LocalFourier
import Langlands.Correspondence.Laumon.FourierRanks

/-!
# Rank and Swan conductor of Laumon's local Fourier transform `F^(0,∞')`

Statement of Laumon 1987, Théorème (2.4.3)(i) b), proved in (2.5.5), pp. 167–169: for an
arithmetic lisse input at the origin of rank `r` and Swan conductor `s`, the local Fourier stalk
`F^(0,∞')` is a continuous finite-model representation of rank `r + s` and Swan conductor `s`.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

namespace Langlands.Henniart.Laumon

open LocalNumerical

/-- Regard the coefficient modules of the local Fourier stalks as `ℚ̄_ℓ`-vector spaces
by the constant-section ring homomorphism. -/
abbrev localFourierStalkScalars (ℓ : ℕ) [Fact ℓ.Prime] :
    ModuleCat.{u + 1} (MonObj.Γ (Profinite.padicAlgClRingObj.{u} ℓ)) ⥤
      ModuleCat.{u + 1} (PadicAlgCl ℓ) :=
  ModuleCat.restrictScalars (Profinite.PadicAlgCl.constRingHom ℓ)

/-- An identification of a finite-dimensional representation with the underlying vector
space of a local Fourier stalk intertwines its action with all arithmetic stalk maps. -/
def IsLocalFourierStalkIdentification (ℓ : ℕ) [Fact ℓ.Prime] {G : Type u} [Group G]
    {M : ModuleCat.{u + 1} (MonObj.Γ (Profinite.padicAlgClRingObj.{u} ℓ))}
    (act : G → (M ⟶ M)) (W : FiniteRepresentation.{0, u, u + 1} (PadicAlgCl ℓ) G)
    (θ : W ≃ₗ[PadicAlgCl ℓ] (localFourierStalkScalars ℓ).obj M) : Prop :=
  ∀ σ v, θ (W.representation σ v) = ((localFourierStalkScalars ℓ).map (act σ)).hom (θ v)

/-- **Rank and Swan conductor of `F^(0,∞')`** (Laumon (2.5.5), pp. 167–169).
For every origin monodromy of rank `r` and Swan conductor `s`, the local Fourier stalk
realizes a continuous finite-model representation of rank `r + s` and Swan conductor `s`.
Both Swan conductors are computed after restriction along the completion homomorphism. -/
def LocalFourierZeroInfinityRankSwanStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ψ : AddChar k (PadicAlgCl ℓ)), ψ ≠ 1 →
    ∀ S : LocalFourierSystem k,
      ∀ V : ProEtale.LisseSheaf ℓ (puncturedEnd k .zero),
        let A := fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) V
        let s := ladicSwan (MonoidHom.id _) (A.restrict (completionRestriction k))
        let M := localFourierZeroInfinity ℓ ψ V
        ∃ (W : FiniteRepresentation.{0, u, u + 1} (PadicAlgCl ℓ)
              Gal(endGenericClosure k/endField k))
          (θ : W ≃ₗ[PadicAlgCl ℓ] (localFourierStalkScalars ℓ).obj M),
          IsLocalFourierStalkIdentification ℓ (localFourierZeroInfinityAction ℓ ψ S V) W θ ∧
            IsLadicContinuous ℓ W ∧ IsLadicDefinedOverFiniteExtension ℓ W ∧
            (W.rank : ℝ) = (A.rank : ℝ) + s ∧
            ladicSwan (MonoidHom.id _) (W.restrict (completionRestriction k)) = s

end Langlands.Henniart.Laumon
