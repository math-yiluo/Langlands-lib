import Langlands.Correspondence.Laumon.StrictChartFibreSquares
import Langlands.Correspondence.Laumon.VanishingCyclesComparisons
import WeilConjectures.SixFunctors.NearbyCycles.OpenExchange

/-!
# Nearby stalks along weakly étale chart maps

A morphism `u : X₁ ⟶ X₂` over the base induces a morphism of the nearby-cycles models of
the strict charts. When `u` is weakly étale, nearby cycles commute with pullback along it,
so the nearby stalk of a pulled-back complex at a geometric point is the nearby stalk of the
original complex at the image point.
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

section Exchange

variable {k : Type u} [Field k] {A : Type u} [CommRing A] (ι : A →+* endStrictRing k)
  (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {X₁ X₂ : Scheme.{u}} {f₁ : X₁ ⟶ Spec (.of A)} {f₂ : X₂ ⟶ Spec (.of A)}
  (u : X₁ ⟶ X₂) (hu : u ≫ f₂ = f₁)

/-- The map of strict charts induced by a weakly étale map is weakly étale. -/
theorem weaklyEtale_strictChartMap [WeaklyEtale u] : WeaklyEtale (strictChartMap ι u hu) :=
  MorphismProperty.of_isPullback (P := @WeaklyEtale) (isPullback_strictChartMap ι u hu).flip
    inferInstance

/-- For a weakly étale map `u` over the base, the nearby stalk of `Lu^* B` at a geometric point
`w` of the source special fibre is the nearby stalk of `B` at the image of `w`. -/
def chartNearbyStalkPullbackIso [WeaklyEtale u]
    (B : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology X₂) Ab.{u + 1})
      (condensedRingObj Λ X₂)))
    {F : Type u} [CommRing F] (w : Spec (.of F) ⟶ strictChartSpecial ι f₁) :
    L((w)^*⟦Λ⟧).obj (chartNearbyCycles Λ ι f₁ (L((u)^*⟦Λ⟧).obj B)) ≅
      L((w ≫ strictChartSpecialMap ι u hu)^*⟦Λ⟧).obj (chartNearbyCycles Λ ι f₂ B) :=
  haveI := isIso_pullbackExchange_traitNearbyModelMap_of_weaklyEtale Λ (ι := ι) u hu
  L((w)^*⟦Λ⟧).mapIso (((traitNearbyModel ι f₁).nearbyCycles Λ).mapIso
      (((leftDerivedUpperStarComp Λ (strictChartProjection ι f₁) u).app B).symm ≪≫
        (leftDerivedUpperStarCompOfEq Λ (strictChartMap_projection ι u hu)).app B)) ≪≫
    L((w)^*⟦Λ⟧).mapIso (asIso (((traitNearbyModelMap ι u hu).pullbackExchange Λ).app
      (strictChartPullback Λ ι f₂ B))).symm ≪≫
    ((leftDerivedUpperStarComp Λ w (strictChartSpecialMap ι u hu)).app
      (chartNearbyCycles Λ ι f₂ B)).symm

/-- Vanishing of the nearby stalk at the image point implies vanishing of the nearby stalk of
the pulled-back complex. -/
theorem isZero_chartNearbyStalk_pullback_of_weaklyEtale [WeaklyEtale u]
    (B : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology X₂) Ab.{u + 1})
      (condensedRingObj Λ X₂)))
    {F : Type u} [CommRing F] (w : Spec (.of F) ⟶ strictChartSpecial ι f₁)
    (h : IsZero (L((w ≫ strictChartSpecialMap ι u hu)^*⟦Λ⟧).obj (chartNearbyCycles Λ ι f₂ B))) :
    IsZero (L((w)^*⟦Λ⟧).obj (chartNearbyCycles Λ ι f₁ (L((u)^*⟦Λ⟧).obj B))) :=
  h.of_iso (chartNearbyStalkPullbackIso ι Λ u hu B w)

end Exchange

section RationalPoint

variable {k : Type u} [Field k] {X₁ X₂ : Scheme.{u}} {f₁ : X₁ ⟶ Spec (.of (endRing k))}
  {f₂ : X₂ ⟶ Spec (.of (endRing k))} (u : X₁ ⟶ X₂) (hu : u ≫ f₂ = f₁)

/-- The lift of a rational special point, followed by the map of strict special fibres, is the
lift of its image. -/
theorem rationalStrictChartPoint_comp_strictChartSpecialMap (x₀ : Spec (.of k) ⟶ X₁)
    (hx₀ : x₀ ≫ f₁ = Spec.map (CommRingCat.ofHom (endResidue k))) :
    rationalStrictChartPoint x₀ hx₀ ≫ strictChartSpecialMap (endStrictRingHom k) u hu =
      rationalStrictChartPoint (x₀ ≫ u) ((Category.assoc _ _ _).trans
        ((congrArg (x₀ ≫ ·) hu).trans hx₀)) := by
  apply pullback.hom_ext
  · simp only [rationalStrictChartPoint, strictChartSpecialMap, strictChartMap, pullback.map,
      Category.assoc, pullback.lift_fst_assoc, pullback.lift_fst]
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst_assoc, pullback.lift_fst]
    · simp only [Category.assoc, pullback.lift_snd, Category.comp_id]
  · simp only [rationalStrictChartPoint, strictChartSpecialMap, pullback.map, Category.assoc,
      pullback.lift_snd, Category.comp_id]

/-- The lift of a rational special point depends only on the point. -/
theorem rationalStrictChartPoint_congr {f : X₁ ⟶ Spec (.of (endRing k))}
    {x₀ x₁ : Spec (.of k) ⟶ X₁} (e : x₀ = x₁)
    (hx₀ : x₀ ≫ f = Spec.map (CommRingCat.ofHom (endResidue k)))
    (hx₁ : x₁ ≫ f = Spec.map (CommRingCat.ofHom (endResidue k))) :
    rationalStrictChartPoint x₀ hx₀ = rationalStrictChartPoint x₁ hx₁ := by
  subst e
  rfl

end RationalPoint

end Langlands.Henniart.Laumon
