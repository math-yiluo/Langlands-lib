import Langlands.Correspondence.Laumon.ChartSpecializationRestriction

/-!
# Isomorphisms of vanishing cycles on strict charts

Vanishing cycles on the strict chart respect isomorphisms of the input, and their
weakly étale pullback is isomorphic to the vanishing cycles of the pullback. Both
comparisons use isomorphisms of distinguished triangles on isomorphic specialization
arrows.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

variable {k : Type u} [Field k]
  (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {A : Type u} [CommRing A] {ι : A →+* endStrictRing k}

local notation "DΛ[" X "]" => DerivedCategory (CategoryTheory.Mod
  (Sheaf (Scheme.ProEt.topology X) Ab) (condensedRingObj Λ X))

section Cone

variable {C D : Type*} [Category C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- A triangulated functor `F`, an arrow `u` of the source and an arrow `u'` of the target, and
invertible maps `a` and `b` with `F u ≫ b = a ≫ u'` give an isomorphism from the image under `F`
of the third vertex of the chosen triangle on `u` to the third vertex of the chosen triangle
on `u'`. -/
def chosenCoconeObj₃IsoOfCommSq {F : C ⥤ D} [F.CommShift ℤ] [F.IsTriangulated] {X Y : C}
    {X' Y' : D} {u : X ⟶ Y} {u' : X' ⟶ Y'} {a : F.obj X ⟶ X'} {b : F.obj Y ⟶ Y'}
    (comm : F.map u ≫ b = a ≫ u') (ha : IsIso a) (hb : IsIso b) :
    F.obj (chosenCoconeTriangle u).obj₃ ≅ (chosenCoconeTriangle u').obj₃ :=
  Triangle.π₃.mapIso <| isoTriangleOfIso₁₂ (F.mapTriangle.obj (chosenCoconeTriangle u))
    (chosenCoconeTriangle u') (F.map_distinguished _ (chosenCoconeTriangle_distinguished u))
    (chosenCoconeTriangle_distinguished u') (@asIso _ _ _ _ a ha) (@asIso _ _ _ _ b hb) comm

end Cone

section Complex

variable {X : Scheme.{u}} (f : X ⟶ Spec (.of A))

/-- Isomorphic inputs give isomorphic vanishing cycles on the strict chart. -/
def chartVanishingCyclesIsoOfIso {K K' : DΛ[strictChart ι f]} (e : K ≅ K') :
    chartVanishingCycles Λ f K ≅ chartVanishingCycles Λ f K' :=
  Triangle.π₃.mapIso <| isoTriangleOfIso₁₂ _ _
    (chosenCoconeTriangle_distinguished (chartSpecialization Λ f K))
    (chosenCoconeTriangle_distinguished (chartSpecialization Λ f K'))
    (L(((traitNearbyModel ι f).i)^*⟦Λ⟧).mapIso e)
    (((traitNearbyModel ι f).nearbyCycles Λ).mapIso e)
    (chartSpecialization_naturality Λ f e.hom)

/-- Isomorphic complexes on the arithmetic chart give isomorphic vanishing cycles. -/
def vanishingCyclesIsoOfIso {B B' : DΛ[X]} (e : B ≅ B') :
    vanishingCycles Λ (ι := ι) f B ≅ vanishingCycles Λ (ι := ι) f B' :=
  chartVanishingCyclesIsoOfIso Λ f (L((strictChartProjection ι f)^*⟦Λ⟧).mapIso e)

end Complex

section Pullback

variable {X₁ X₂ : Scheme.{u}} {f₁ : X₁ ⟶ Spec (.of A)} {f₂ : X₂ ⟶ Spec (.of A)}
  (g : X₁ ⟶ X₂) (hg : g ≫ f₂ = f₁) [WeaklyEtale g]

/-- For a weakly étale map of arithmetic charts over the same trait, the pullback exchange of
nearby cycles of the induced map of strict-chart models is an isomorphism. -/
theorem isIso_pullbackExchange_traitNearbyModelMap_of_weaklyEtale :
    IsIso ((traitNearbyModelMap ι g hg).pullbackExchange Λ) := by
  have : WeaklyEtale (traitNearbyModelMap ι g hg).total :=
    MorphismProperty.of_isPullback (P := @WeaklyEtale) (isPullback_strictChartMap ι g hg).flip
      inferInstance
  exact (traitNearbyModelMap ι g hg).isIso_pullbackExchange_of_weaklyEtale Λ
    (isPullback_traitNearbyGenericMap ι g hg).flip

/-- The vanishing cycles of a complex on a strict chart commute with weakly étale
pullback to another strict chart: the two sides are isomorphic. -/
theorem nonempty_chartVanishingCyclesPullbackIso (K : DΛ[strictChart ι f₂]) :
    Nonempty (L((strictChartSpecialMap ι g hg)^*⟦Λ⟧).obj (chartVanishingCycles Λ f₂ K) ≅
      chartVanishingCycles Λ f₁ (L((strictChartMap ι g hg)^*⟦Λ⟧).obj K)) := by
  have := isIso_pullbackExchange_traitNearbyModelMap_of_weaklyEtale Λ (ι := ι) g hg
  exact ⟨chosenCoconeObj₃IsoOfCommSq
    (chartSpecialization_pullbackExchange Λ f₁ f₂ (traitNearbyModelMap ι g hg) rfl
      (traitNearbyModelMap ι g hg).commSq_i K)
    (NatIso.isIso_app_of_isIso _ _) (NatIso.isIso_app_of_isIso _ _)⟩

/-- Vanishing cycles commute with weakly étale pullback of a complex on the arithmetic
chart: the pullback of the cycles along the induced map of strict special fibres is
isomorphic to the cycles of the pullback. -/
theorem nonempty_vanishingCyclesPullbackIso (B : DΛ[X₂]) :
    Nonempty (L((strictChartSpecialMap ι g hg)^*⟦Λ⟧).obj (vanishingCycles Λ (ι := ι) f₂ B) ≅
      vanishingCycles Λ (ι := ι) f₁ (L((g)^*⟦Λ⟧).obj B)) := by
  obtain ⟨e⟩ := nonempty_chartVanishingCyclesPullbackIso Λ g hg (strictChartPullback Λ ι f₂ B)
  exact ⟨e ≪≫ chartVanishingCyclesIsoOfIso Λ f₁
    ((leftDerivedUpperStarComp Λ (strictChartMap ι g hg)
        (strictChartProjection ι f₂)).symm.app B ≪≫
      (leftDerivedUpperStarCompOfEq Λ (strictChartMap_projection ι g hg).symm).app B)⟩

end Pullback

end Langlands.Henniart.Laumon
