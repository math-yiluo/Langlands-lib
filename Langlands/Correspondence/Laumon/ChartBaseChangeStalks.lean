import Langlands.CategoryTheory.FunctorialConeTransportSquares
import Langlands.Correspondence.Laumon.ChartVanishingBaseChange
import Langlands.Tactic.ApplySyntactic

/-!
# Stalks of the base change of vanishing cycles of two strict charts
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated MonoidalCategory

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

open Langlands.CategoryTheory (FunctorialCone)

section Stalks

variable {k : Type u} [Field k] {A₀ A₁ : Type u} [CommRing A₀] [CommRing A₁] (r : A₀ →+* A₁)
  {X : Scheme.{u}} (f : X ⟶ Spec (.of A₀)) (ι₀ : A₀ →+* endStrictRing k)
  (ι₁ : A₁ →+* endStrictRing k) (h : ι₁.comp r = ι₀)
  (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  (hW : StrictTraitGenericPointsWeaklyEtaleStatement.{u})

/-- Maps of vanishing cycles that are the transported maps of the specialization cone send
images of isomorphisms to isomorphisms. -/
theorem isIso_vanishingCyclesMaps_map {A : Type u} [CommRing A] {ι : A →+* endStrictRing k}
    {Y : Scheme.{u}} {fY : Y ⟶ Spec (.of A)} (S : VanishingCyclesMaps ι fY)
    (hS : ∀ {K K' : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChart ι fY)) Ab.{u + 1})
      (condensedRingObj Λ (strictChart ι fY)))} (g : K ⟶ K'),
      S.map Λ g = (chartSpecializationCone Λ (ι := ι) fY hW).transportMap
        (chartVanishingTriangle_distinguished Λ (ι := ι) fY) g)
    {𝒞 : Type*} [Category* 𝒞] (P : 𝒞 ⥤ DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChart ι fY)) Ab.{u + 1})
      (condensedRingObj Λ (strictChart ι fY))))
    {P₁ P₂ : 𝒞} (g : P₁ ⟶ P₂) (hg : IsIso g) : IsIso (S.map Λ (P.map g)) := by
  rw [hS]
  exact FunctorialCone.isIso_transportMap_hom _ _ (P.mapIso (asIso g))

/-- The comparison of stalk complexes through a base change `t` of the vanishing-cycles triangle
with invertible third component is an isomorphism when the maps of vanishing cycles on the
changed chart are the transported ones and the map `e` of inputs is an isomorphism. -/
theorem isIso_chartBaseChangeTransformMap (B : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X)))
    (t : ChartBaseChangeExchange r f ι₀ ι₁ h Λ B) (ht : IsIso t.hom₃)
    (S₁ : VanishingCyclesMaps ι₁ (chartBaseChangeMap r f))
    (hS₁ : ∀ {K K' : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChart ι₁ (chartBaseChangeMap r f))) Ab.{u + 1})
      (condensedRingObj Λ (strictChart ι₁ (chartBaseChangeMap r f))))} (g : K ⟶ K'),
      S₁.map Λ g = (chartSpecializationCone Λ (ι := ι₁) (chartBaseChangeMap r f) hW).transportMap
        (chartVanishingTriangle_distinguished Λ (ι := ι₁) (chartBaseChangeMap r f)) g)
    {B₁ : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (chartBaseChange r f)) Ab.{u + 1})
      (condensedRingObj Λ (chartBaseChange r f)))}
    (e : chartBaseChangePullback r f Λ B ⟶ B₁) (he : IsIso e)
    {x₀ : Spec (.of (strictResidueRing k)) ⟶ strictChartSpecial ι₀ f}
    (x₁ : Spec (.of (strictResidueRing k)) ⟶ strictChartSpecial ι₁ (chartBaseChangeMap r f))
    (hx : x₁ ≫ strictChartBaseChangeSpecial r f ι₀ ι₁ h = x₀) :
    IsIso (chartBaseChangeTransformMap r f ι₀ ι₁ h Λ B t S₁ e x₁ hx) := by
  unfold chartBaseChangeTransformMap chartBaseChangeStalkMap pointComplexMap
  apply_syntactic @Functor.map_isIso
  apply_syntactic @Functor.map_isIso
  apply_syntactic @IsIso.comp_isIso'
  · apply_syntactic @IsIso.comp_isIso'
    · apply_syntactic @NatIso.hom_app_isIso
    · apply_syntactic @Functor.map_isIso
      apply_syntactic ht
  · apply_syntactic @Functor.map_isIso
    apply_syntactic @isIso_vanishingCyclesMaps_map
    · exact hW
    · exact @hS₁
    · exact he

set_option maxHeartbeats 1000000 in
/-- The third components of the base changes of the vanishing-cycles triangles of `B` and `B'`
intertwine the maps of vanishing cycles of `g : B ⟶ B'` and of its pullback to the changed chart,
when the maps of vanishing cycles on both charts are the transported ones. -/
theorem chartBaseChangeExchange_hom₃_naturality
    (S₀ : VanishingCyclesMaps ι₀ f)
    (hS₀ : ∀ {K K' : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChart ι₀ f)) Ab.{u + 1})
      (condensedRingObj Λ (strictChart ι₀ f)))} (g : K ⟶ K'),
      S₀.map Λ g = (chartSpecializationCone Λ (ι := ι₀) f hW).transportMap
        (chartVanishingTriangle_distinguished Λ (ι := ι₀) f) g)
    (S₁ : VanishingCyclesMaps ι₁ (chartBaseChangeMap r f))
    (hS₁ : ∀ {K K' : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChart ι₁ (chartBaseChangeMap r f))) Ab.{u + 1})
      (condensedRingObj Λ (strictChart ι₁ (chartBaseChangeMap r f))))} (g : K ⟶ K'),
      S₁.map Λ g = (chartSpecializationCone Λ (ι := ι₁) (chartBaseChangeMap r f) hW).transportMap
        (chartVanishingTriangle_distinguished Λ (ι := ι₁) (chartBaseChangeMap r f)) g)
    {B B' : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X))} (g : B ⟶ B') :
    L((strictChartBaseChangeSpecial r f ι₀ ι₁ h)^*⟦Λ⟧).map
        (S₀.map Λ (L((strictChartProjection ι₀ f)^*⟦Λ⟧).map g)) ≫
        (chartBaseChangeExchange r f ι₀ ι₁ h Λ hW B').hom₃ =
      (chartBaseChangeExchange r f ι₀ ι₁ h Λ hW B).hom₃ ≫
        S₁.map Λ (L((strictChartProjection ι₁ (chartBaseChangeMap r f))^*⟦Λ⟧).map
          (L((chartBaseChangeProjection r f)^*⟦Λ⟧).map g)) := by
  have h₁ := strictChartBaseChangeVanishing_naturality r f ι₀ ι₁ h Λ hW g
  rw [← hS₀, ← hS₁, ← chartBaseChangeExchange_hom₃ r f ι₀ ι₁ h Λ hW B,
    ← chartBaseChangeExchange_hom₃ r f ι₀ ι₁ h Λ hW B'] at h₁
  exact h₁

set_option maxHeartbeats 1000000 in
/-- Maps of vanishing cycles that are the transported maps of the strict-chart specialization
cone carry commutative squares of inputs to commutative squares. -/
theorem vanishingCyclesMaps_map_comp_eq {A : Type u} [CommRing A] {ι : A →+* endStrictRing k}
    {Y : Scheme.{u}} {fY : Y ⟶ Spec (.of A)} (S : VanishingCyclesMaps ι fY)
    (hS : ∀ {K K' : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChart ι fY)) Ab.{u + 1})
      (condensedRingObj Λ (strictChart ι fY)))} (g : K ⟶ K'),
      S.map Λ g = (chartSpecializationCone Λ (ι := ι) fY hW).transportMap
        (chartVanishingTriangle_distinguished Λ (ι := ι) fY) g)
    {𝒞 : Type*} [Category* 𝒞] (P : 𝒞 ⥤ DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChart ι fY)) Ab.{u + 1})
      (condensedRingObj Λ (strictChart ι fY))))
    {P₁ P₂ P₃ P₄ : 𝒞} {a : P₁ ⟶ P₂} {b : P₂ ⟶ P₄} {c : P₁ ⟶ P₃} {d : P₃ ⟶ P₄}
    (hab : a ≫ b = c ≫ d) :
    S.map Λ (P.map a) ≫ S.map Λ (P.map b) = S.map Λ (P.map c) ≫ S.map Λ (P.map d) := by
  rw [hS, hS, hS, hS]
  exact FunctorialCone.transportMap_map_comp_eq _ _ P hab

/-- The comparison of stalk complexes through base changes `t`, `t'` of the vanishing-cycles
triangles of `B` and `B'` is natural: for `g : B ⟶ B'` and maps `e`, `e'`, `g₁` of inputs on the
changed chart with `L(b^*)(g) ≫ e' = e ≫ g₁`, it intertwines the maps of stalks of vanishing
cycles of `g` and of `g₁`, when the third components of `t`, `t'` intertwine the maps of
vanishing cycles of `g` and of its pullback and the maps of vanishing cycles on the changed chart
are the transported ones. -/
theorem chartBaseChangeTransformMap_naturality
    (S₀ : VanishingCyclesMaps ι₀ f)
    (S₁ : VanishingCyclesMaps ι₁ (chartBaseChangeMap r f))
    (hS₁ : ∀ {K K' : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChart ι₁ (chartBaseChangeMap r f))) Ab.{u + 1})
      (condensedRingObj Λ (strictChart ι₁ (chartBaseChangeMap r f))))} (g : K ⟶ K'),
      S₁.map Λ g = (chartSpecializationCone Λ (ι := ι₁) (chartBaseChangeMap r f) hW).transportMap
        (chartVanishingTriangle_distinguished Λ (ι := ι₁) (chartBaseChangeMap r f)) g)
    {B B' : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X))} (g : B ⟶ B')
    (t : ChartBaseChangeExchange r f ι₀ ι₁ h Λ B) (t' : ChartBaseChangeExchange r f ι₀ ι₁ h Λ B')
    (ht : L((strictChartBaseChangeSpecial r f ι₀ ι₁ h)^*⟦Λ⟧).map
        (S₀.map Λ (L((strictChartProjection ι₀ f)^*⟦Λ⟧).map g)) ≫ t'.hom₃ =
      t.hom₃ ≫ S₁.map Λ (L((strictChartProjection ι₁ (chartBaseChangeMap r f))^*⟦Λ⟧).map
          (L((chartBaseChangeProjection r f)^*⟦Λ⟧).map g)))
    {B₁ B₁' : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (chartBaseChange r f)) Ab.{u + 1})
      (condensedRingObj Λ (chartBaseChange r f)))}
    (e : chartBaseChangePullback r f Λ B ⟶ B₁) (e' : chartBaseChangePullback r f Λ B' ⟶ B₁')
    (g₁ : B₁ ⟶ B₁')
    (he : L((chartBaseChangeProjection r f)^*⟦Λ⟧).map g ≫ e' = e ≫ g₁)
    {x₀ : Spec (.of (strictResidueRing k)) ⟶ strictChartSpecial ι₀ f}
    (x₁ : Spec (.of (strictResidueRing k)) ⟶ strictChartSpecial ι₁ (chartBaseChangeMap r f))
    (hx : x₁ ≫ strictChartBaseChangeSpecial r f ι₀ ι₁ h = x₀) :
    pointComplexMap Λ (L((x₀)^*⟦Λ⟧).map
        (S₀.map Λ (L((strictChartProjection ι₀ f)^*⟦Λ⟧).map g))) ≫
      chartBaseChangeTransformMap r f ι₀ ι₁ h Λ B' t' S₁ e' x₁ hx =
    chartBaseChangeTransformMap r f ι₀ ι₁ h Λ B t S₁ e x₁ hx ≫
      pointComplexMap Λ (L((x₁)^*⟦Λ⟧).map
        (S₁.map Λ (L((strictChartProjection ι₁ (chartBaseChangeMap r f))^*⟦Λ⟧).map g₁))) := by
  have h₂ := vanishingCyclesMaps_map_comp_eq Λ hW S₁ hS₁
    L((strictChartProjection ι₁ (chartBaseChangeMap r f))^*⟦Λ⟧) he
  have key := Langlands.CategoryTheory.comp_comp_eq_of_eq ht h₂
  unfold chartBaseChangeTransformMap chartBaseChangeStalkMap pointComplexMap
  apply_syntactic @Langlands.CategoryTheory.map_map_comp_app_comp_map_eq
  case key => apply_syntactic key

end Stalks

end Langlands.Henniart.Laumon
