import Langlands.Correspondence.Laumon.LocalTameFourierNearbyReductionStatement

/-!
# Proof of the reduction of the tame character formulas to nearby stalks

An equivariant isomorphism transports equivariant isomorphism classes. The nearby-to-vanishing
comparison of `LocalFourierNearby` therefore turns the nearby computations into Laumon's formulas
for every compatible local Fourier system.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

section Generic

/-- An equivariant isomorphism transports equivariant isomorphism classes. -/
theorem isEquivariantlyIsomorphic_of_equivariantIso {R : Type*} [Ring R] {G : Type*}
    {M M' N : ModuleCat.{u + 1} R} {ρ₁ : G → (M ⟶ M)} {ρ₂ : G → (M' ⟶ M')}
    {ρ : G → (N ⟶ N)} (e : M ≅ M') (he : ∀ g, ρ₁ g ≫ e.hom = e.hom ≫ ρ₂ g)
    (h : IsEquivariantlyIsomorphic ρ₁ ρ) : IsEquivariantlyIsomorphic ρ₂ ρ := by
  obtain ⟨a, ha⟩ := h
  refine ⟨e.symm ≪≫ a, fun g ↦ ?_⟩
  have hw : ρ₂ g ≫ e.inv = e.inv ≫ ρ₁ g := by
    rw [Iso.comp_inv_eq, Category.assoc, he, Iso.inv_hom_id_assoc]
  change ρ₂ g ≫ (e.inv ≫ a.hom) = (e.inv ≫ a.hom) ≫ ρ g
  rw [← Category.assoc, hw, Category.assoc, ha, Category.assoc]

end Generic

section Transport

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  (ψ : AddChar k (PadicAlgCl ℓ)) (φ : LocalFourierPhase)

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "DΛ[" X "]" => DerivedCategory (CategoryTheory.Mod
  (Sheaf (Scheme.ProEt.topology X) Ab) (condensedRingObj Λ X))
local notation "η" => puncturedEnd k FourierEnd.zero

/-- Transport a computed nearby action to the action of a compatible local Fourier system. -/
theorem localFourierStalk_equivariantlyIsomorphic_of_nearby (C : DΛ[η]) (S : LocalFourierSystem k)
    {N : ModuleCat.{u + 1} (MonObj.Γ Λ)}
    {ρ : Gal(endGenericClosure k/endField k) → (N ⟶ N)}
    (h : IsEquivariantlyIsomorphic (localFourierNearbyStalkAction ℓ ψ φ C) ρ) :
    IsEquivariantlyIsomorphic (localFourierStalkAction ℓ ψ φ S C) ρ :=
  isEquivariantlyIsomorphic_of_equivariantIso (localFourierNearbyComparisonIso ℓ ψ φ C)
    (localFourierNearbyComparisonIso_equivariant ℓ ψ φ C S) h

end Transport

/-- Laumon (2.5.3.1) for every compatible system follows from the nearby computations. -/
theorem localFourierTameNearbyReduction : LocalFourierTameNearbyReductionStatement.{u} := by
  intro h k _ _ ℓ _ _ ψ hψ S
  obtain ⟨⟨h₀, h₁, h₂⟩, hK⟩ := h k ℓ ψ hψ
  let C := localFourierInput (k := k) ℓ (ProEtale.LisseSheaf.unit ℓ)
  refine ⟨⟨localFourierStalk_equivariantlyIsomorphic_of_nearby ℓ ψ .zeroInfinity C S h₀,
    localFourierStalk_equivariantlyIsomorphic_of_nearby ℓ ψ .infinityZero C S h₁,
    h₂.of_iso (localFourierNearbyComparisonIso ℓ ψ .infinityInfinity C).symm⟩, ?_⟩
  intro n _ ζ₀ hζ₀ χ hχ
  obtain ⟨h₀, h₁, h₂⟩ := hK n ζ₀ hζ₀ χ hχ
  let C₀ := localFourierInput ℓ (endKummerSheaf k ℓ n hζ₀ .zero χ)
  let Cinf := localFourierInput ℓ (endKummerSheaf k ℓ n hζ₀ .infinity χ)
  exact ⟨localFourierStalk_equivariantlyIsomorphic_of_nearby ℓ ψ .zeroInfinity C₀ S h₀,
    localFourierStalk_equivariantlyIsomorphic_of_nearby ℓ ψ .infinityZero Cinf S h₁,
    h₂.of_iso (localFourierNearbyComparisonIso ℓ ψ .infinityInfinity Cinf).symm⟩

end Langlands.Henniart.Laumon
