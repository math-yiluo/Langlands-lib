import Langlands.Correspondence.Laumon.LocalFourierTameInfinityKernel
import Langlands.Correspondence.Laumon.LocalFourierNearby

/-!
# Vanishing of `F^(∞,∞')` for a nontrivial Kummer character

The local Fourier product maps to the tame infinity chart by a weakly étale map `u` over the
target trait, sending the pair of closed points to the point `(t,s') = (0,s')`, and the local
`(∞,∞')` kernel of the Kummer input `K_χ(t)` is the pullback of the tame infinity kernel along
`u`. Nearby cycles commute with weakly étale pullback, so the nearby stalk of the local kernel
at the closed pair is the nearby stalk of the tame infinity kernel at `(0,s')`. Hence the
vanishing of that nearby stalk, Lemme (2.5.3.2) of Laumon (1987) in the form of the second part
of `TameFourierInfinityNearbyVanishingStatement`, gives the vanishing of the degree-one nearby
stalk of the local kernel and of `F^(∞,∞')(K_χ)`.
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

variable {k : Type u} [Field k] {A : Type u} [CommRing A] (ι : A →+* endStrictRing k)
  (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

private theorem derivedHomology_additive (C : Type*) [Category C] [Abelian C]
    [HasDerivedCategory C] (n : ℤ) :
    (DerivedCategory.homologyFunctor C n).Additive :=
  Functor.additive_of_preserves_binary_products _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
/-- Ordinary cohomology `H^n(RΓ(Y, Ra_* -))` is an additive functor. -/
private theorem ordinaryCohomology_additive {X Y : Scheme.{u}} (a : X ⟶ Y) (n : ℤ) :
    (condensedRingOrdinaryCohomology Λ a n).Additive := by
  let pushforward := CondensedRing.lowerStar Λ a
  let sections := condensedRingCoefficientSections Λ Y
  let cohomology := DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) n
  have : pushforward.rightDerivedFunctor.Additive :=
    Functor.additive_rightDerivedFunctor (CondensedRing.lowerStar Λ a)
  have : sections.rightDerivedFunctor.Additive :=
    Functor.additive_rightDerivedFunctor (condensedRingCoefficientSections Λ Y)
  have : cohomology.Additive :=
    derivedHomology_additive (ModuleCat.{u + 1} (MonObj.Γ Λ)) n
  change ((pushforward.rightDerivedFunctor ⋙ sections.rightDerivedFunctor) ⋙ cohomology).Additive
  infer_instance

/-- The stalk cohomology of a complex on the strict special fibre vanishes in every degree at
a point where the stalk complex is zero. -/
theorem isZero_pointStalkCohomology_of_isZero {X : Scheme.{u}} (f : X ⟶ Spec (.of A))
    (C : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology (strictChartSpecial ι f)) Ab.{u + 1})
      (condensedRingObj Λ (strictChartSpecial ι f))))
    {F : Type u} [CommRing F] (x : Spec (.of F) ⟶ strictChartSpecial ι f)
    (h : IsZero (L((x)^*⟦Λ⟧).obj C)) (n : ℤ) :
    IsZero (pointStalkCohomology Λ f C x n) := by
  have : (condensedRingOrdinaryCohomology Λ (toSpecZ (Spec (.of F))) n).Additive :=
    ordinaryCohomology_additive Λ (toSpecZ (Spec (.of F))) n
  exact Functor.map_isZero (condensedRingOrdinaryCohomology Λ (toSpecZ (Spec (.of F))) n) h

variable {X₁ X₂ : Scheme.{u}} {f₁ : X₁ ⟶ Spec (.of A)} {f₂ : X₂ ⟶ Spec (.of A)}
  (u : X₁ ⟶ X₂) (hu : u ≫ f₂ = f₁)

/-- Let `u` be weakly étale over the base and `B₁ ≅ Lu^* B₂`. If the nearby stalk of `B₂`
vanishes at the image `w'` of a point `w` of the strict special fibre of `X₁`, then the nearby stalk
cohomology of `B₁` at `w`, computed on the second vertex of the specialization triangle,
vanishes in every degree. -/
theorem isZero_pointStalkCohomology_nearby_of_weaklyEtale [WeaklyEtale u]
    (B₁ : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology X₁) Ab.{u + 1})
      (condensedRingObj Λ X₁)))
    (B₂ : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology X₂) Ab.{u + 1})
      (condensedRingObj Λ X₂)))
    (e : L((u)^*⟦Λ⟧).obj B₂ ≅ B₁)
    {F : Type u} [CommRing F] (w : Spec (.of F) ⟶ strictChartSpecial ι f₁)
    (w' : Spec (.of F) ⟶ strictChartSpecial ι f₂) (hw : w ≫ strictChartSpecialMap ι u hu = w')
    (h : IsZero (arithmeticNearbyStalk Λ (ι := ι) (f := f₂) B₂ w'))
    (n : ℤ) :
    IsZero (pointStalkCohomology Λ f₁
      (chartVanishingTriangle Λ f₁ (strictChartPullback Λ ι f₁ B₁)).obj₂ w n) := by
  subst hw
  have h₁ : IsZero (L((w)^*⟦Λ⟧).obj (chartNearbyCycles Λ ι f₁ (L((u)^*⟦Λ⟧).obj B₂))) :=
    isZero_chartNearbyStalk_pullback_of_weaklyEtale ι Λ u hu B₂ w h
  have h₂ : IsZero (L((w)^*⟦Λ⟧).obj (chartNearbyCycles Λ ι f₁ B₁)) :=
    h₁.of_iso (L((w)^*⟦Λ⟧).mapIso (((traitNearbyModel ι f₁).nearbyCycles Λ).mapIso
      (L((strictChartProjection ι f₁)^*⟦Λ⟧).mapIso e.symm)))
  exact isZero_pointStalkCohomology_of_isZero ι Λ f₁ _ w h₂ n

end Generic

section Kummer

variable (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  (n : ℕ) [NeZero n] {ζ₀ : k} (hζ₀ : IsPrimitiveRoot ζ₀ n)
  (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) (ψ : AddChar k (PadicAlgCl ℓ))

local notation "Λ" => Profinite.padicAlgClRingObj ℓ

/-- If the nearby stalk of the tame infinity kernel vanishes at the point `(0,s')`, then the
degree-one nearby stalk at the closed pair of the local `(∞,∞')` kernel of the Kummer input
`K_χ(t)` vanishes. -/
theorem isZero_localFourierNearbyStalk_kummer_of_tameInfinityKernel
    (h : IsZero (arithmeticNearbyStalk Λ (ι := endStrictRingHom k)
      (f := tameInfinityProjection k) (tameInfinityKernel k ℓ n hζ₀ χ ψ)
      (tameInfinityStrictPoint k))) :
    IsZero (localFourierNearbyStalk ℓ ψ .infinityInfinity
      (localFourierInput ℓ (endKummerSheaf k ℓ n hζ₀ .infinity χ))) := by
  obtain ⟨e⟩ := nonempty_iso_localFourierToTameInfinityChart_tameInfinityKernel k ℓ n hζ₀ χ ψ
  exact isZero_pointStalkCohomology_nearby_of_weaklyEtale (endStrictRingHom k) Λ
    (localFourierToTameInfinityChart k) (localFourierToTameInfinityChart_comp k) _ _ e
    (F := strictResidueRing k) (localFourierStrictPoint k) (tameInfinityStrictPoint k)
    (localFourierStrictPoint_comp_toTameInfinityChart k) h 1

/-- `TameFourierInfinityNearbyVanishingStatement` gives, for `χ ≠ 1` and `ψ ≠ 1`, the vanishing
of the degree-one nearby stalk of the local `(∞,∞')` kernel of `K_χ(t)`. -/
theorem isZero_localFourierNearbyStalk_kummer_infinityInfinity
    (hV : TameFourierInfinityNearbyVanishingStatement.{u}) (hχ : χ ≠ 1) (hψ : ψ ≠ 1) :
    IsZero (localFourierNearbyStalk ℓ ψ .infinityInfinity
      (localFourierInput ℓ (endKummerSheaf k ℓ n hζ₀ .infinity χ))) :=
  isZero_localFourierNearbyStalk_kummer_of_tameInfinityKernel k ℓ n hζ₀ χ ψ
    (hV k ℓ n ζ₀ hζ₀ χ ψ hχ hψ).2

/-- `TameFourierInfinityNearbyVanishingStatement` gives, for `χ ≠ 1` and `ψ ≠ 1`, the vanishing
of the local Fourier transform `F^(∞,∞')(K_χ(t))` (Laumon (2.5.3.1)(ii), p. 165). -/
theorem isZero_localFourierInfinityInfinity_kummer
    (hV : TameFourierInfinityNearbyVanishingStatement.{u}) (hχ : χ ≠ 1) (hψ : ψ ≠ 1) :
    IsZero (localFourierInfinityInfinity ℓ ψ (endKummerSheaf k ℓ n hζ₀ .infinity χ)) :=
  (isZero_localFourierNearbyStalk_kummer_infinityInfinity k ℓ n hζ₀ χ ψ hV hχ hψ).of_iso
    (localFourierNearbyComparisonIso ℓ ψ .infinityInfinity _).symm

open scoped ZeroObject in
/-- The isomorphism `F^(∞,∞')(K_χ(t)) ≅ 0` for `χ ≠ 1` and `ψ ≠ 1`, given
`TameFourierInfinityNearbyVanishingStatement`. -/
def localFourierInfinityInfinityKummerIsoZero
    (hV : TameFourierInfinityNearbyVanishingStatement.{u}) (hχ : χ ≠ 1) (hψ : ψ ≠ 1) :
    localFourierInfinityInfinity ℓ ψ (endKummerSheaf k ℓ n hζ₀ .infinity χ) ≅ 0 :=
  (isZero_localFourierInfinityInfinity_kummer k ℓ n hζ₀ χ ψ hV hχ hψ).isoZero

end Kummer

end Langlands.Henniart.Laumon
