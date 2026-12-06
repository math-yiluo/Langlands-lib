import Langlands.Correspondence.Laumon.PointStalkHom
import Langlands.Cohomology.HyperextAbutmentFiltration
import Langlands.Correspondence.Laumon.PerverseStrictTraitSectionsStatement
import Langlands.Correspondence.Laumon.PerverseFiniteTraitSpecializationStatement
import Langlands.Correspondence.Laumon.FourierFiniteNearbyStalk
import Langlands.Correspondence.Laumon.CohomologySheafWeilVanishing
import Langlands.Correspondence.Laumon.PerverseFiniteTraitVanishingDegreeReduction
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FinitelyPresentedStalk
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.BaseChangeTheorems.CoefficientChangeIntegralRational

/-!
# Concentration of the finite-trait vanishing cycles from the sections of `𝓗⁻¹`

Let `F` be a complex on the affine line with perverse Weil realization. Suppose restricting
sections of `𝓗⁻¹F` from the strict trait at a finite point to its geometric generic point is
injective. Then specialization at the geometric special point is injective in degree `-1`, and
hence the vanishing cycles of `F` there are concentrated in degree `-1` (Laumon 1987, (2.3.2)).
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

section Core

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

/-- The scalars `Γ Λ` acting on the regular module over a scheme `X`, through which the
coefficient sections on `X` are `Γ Λ`-modules. -/
abbrev schemeSectionScalars (X : Scheme.{u}) :
    MonObj.Γ Λ →+* (End (Mod.regular (condensedRingObj Λ X)))ᵐᵒᵖ :=
  (Mod.regularEndRingHom.op).comp
    ((RingEquiv.toOpposite _).toRingHom.comp (condensedRingScalarSections Λ X))

set_option maxHeartbeats 800000 in
open DerivedCategory in
/-- Let `K` be a complex on `X` with cohomology in degrees `≥ -1` and `j : U ⟶ X`. If pulling
back along `j` kills no nonzero section of `𝓗⁻¹K`, then the map induced on `H⁻¹` of the derived
sections by the unit `K ⟶ Rj_* Lj^* K` is injective. -/
theorem injective_homology_sections_unit {X U : Scheme.{u}} (j : U ⟶ X)
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X))) [K.IsGE (-1)]
    (hK : ∀ a : Mod.regular (condensedRingObj Λ X) ⟶ (homologyFunctor _ (-1)).obj K,
      (j)^*⟦Λ⟧.map a = 0 → a = 0) :
    Function.Injective ((homologyFunctor _ (-1)).map
      ((condensedRingCoefficientSections Λ X).rightDerivedFunctor.map
        ((derivedUpperStarLowerStarAdjunction Λ j).unit.app K))).hom := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  let E := Langlands.CategoryTheory.rightDerivedCoyonedaSectionsAddEquiv
    (schemeSectionScalars Λ X) (-1)
  let adj := derivedUpperStarLowerStarAdjunction Λ j
  obtain ⟨u, rfl⟩ := (E K).surjective x
  have hu : u ≫ (shiftFunctor _ (-1 : ℤ)).map (adj.unit.app K) = 0 := by
    apply (E _).injective
    rw [Langlands.CategoryTheory.rightDerivedCoyonedaSectionsAddEquiv_naturality]
    exact hx.trans (map_zero _).symm
  let S := (singleFunctor _ 0).obj (Mod.regular (condensedRingObj Λ X))
  let e := shiftFunctorCompIsoId (DerivedCategory (CategoryTheory.Mod
    (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X))) (-1 : ℤ) 1 (by norm_num)
  let u' : (shiftFunctor _ (1 : ℤ)).obj S ⟶ K := (shiftFunctor _ (1 : ℤ)).map u ≫ e.hom.app K
  have hu' : u' ≫ adj.unit.app K = 0 := by
    have h := e.hom.naturality (adj.unit.app K)
    show ((shiftFunctor _ (1 : ℤ)).map u ≫ e.hom.app K) ≫ adj.unit.app K = 0
    rw [Category.assoc]
    erw [← h]
    rw [Functor.comp_map, ← Functor.map_comp_assoc, hu, Functor.map_zero, zero_comp]
  have hL : L((j)^*⟦Λ⟧).map u' = 0 := by
    have h2 : L((j)^*⟦Λ⟧).map u' ≫ L((j)^*⟦Λ⟧).map (adj.unit.app K) = 0 := by
      rw [← Functor.map_comp, hu', Functor.map_zero]
    have h3 := adj.left_triangle_components K
    calc L((j)^*⟦Λ⟧).map u'
        = L((j)^*⟦Λ⟧).map u' ≫ (L((j)^*⟦Λ⟧).map (adj.unit.app K) ≫
            adj.counit.app (L((j)^*⟦Λ⟧).obj K)) := by rw [h3, Category.comp_id]
      _ = 0 := by rw [← Category.assoc, h2, zero_comp]
  have hD : ((j)^*⟦Λ⟧.mapDerivedCategory).map u' = 0 := by
    have h := (leftDerivedUpperStarIsoMapDerivedCategory Λ j).hom.naturality u'
    rw [hL, zero_comp] at h
    exact (cancel_epi _).1 (h.symm.trans (comp_zero).symm)
  have hH : (j)^*⟦Λ⟧.map ((homologyFunctor _ (-1)).map u') = 0 := by
    have h := (Functor.mapDerivedCategoryHomologyFunctorIso (j)^*⟦Λ⟧ (-1)).hom.naturality u'
    simp only [Functor.comp_map, hD, Functor.map_zero, comp_zero] at h
    exact (Iso.cancel_iso_hom_right _ _
      ((Functor.mapDerivedCategoryHomologyFunctorIso (j)^*⟦Λ⟧ (-1)).app K)).1
      (h.trans (zero_comp).symm)
  let i : Mod.regular (condensedRingObj Λ X) ≅ (homologyFunctor _ (-1)).obj
      ((shiftFunctor _ (1 : ℤ)).obj S) :=
    (((homologyFunctor _ 0).shiftIso 1 (-1) 0 (by norm_num)).app S ≪≫
      (singleFunctorCompHomologyFunctorIso _ 0).app _).symm
  have ha : i.hom ≫ (homologyFunctor _ (-1)).map u' = 0 :=
    hK _ (by rw [Functor.map_comp, hH, comp_zero])
  have hHu' : (homologyFunctor _ (-1)).map u' = 0 :=
    (cancel_epi i.hom).1 (ha.trans (comp_zero).symm)
  have hS : TStructure.t.IsLE S 0 :=
    inferInstanceAs (((singleFunctor _ 0).obj (Mod.regular (condensedRingObj Λ X))).IsLE 0)
  have : ((shiftFunctor _ (1 : ℤ)).obj S).IsLE (-1) :=
    TStructure.t.isLE_shift S 0 1 (-1) (by norm_num)
  have hu'0 : u' = 0 :=
    Langlands.Cohomology.HyperextAbutment.eq_zero_of_homologyFunctor_map_eq_zero (-1) u' hHu'
  have hu0 : u = 0 := by
    apply (shiftFunctor _ (1 : ℤ)).map_injective
    rw [Functor.map_zero]
    exact (cancel_mono (e.hom.app K)).1 (hu'0.trans (zero_comp).symm)
  rw [hu0, map_zero]

end Core

section Transport

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

/-- Pullback along `f ≫ g` kills every morphism killed by pullback along `g`. -/
theorem upperStar_comp_map_eq_zero {W Y Z : Scheme.{u}} (f : W ⟶ Y) (g : Y ⟶ Z)
    {M N : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Z) Ab.{u + 1}) (condensedRingObj Λ Z)}
    (a : M ⟶ N) (h : (g)^*⟦Λ⟧.map a = 0) : (f ≫ g)^*⟦Λ⟧.map a = 0 := by
  have hn := (CondensedRing.upperStarComp Λ f g).hom.naturality a
  rw [Functor.comp_map, h, Functor.map_zero, comp_zero] at hn
  exact (Iso.cancel_iso_hom_right _ _ ((CondensedRing.upperStarComp Λ f g).app N)).1
    (hn.trans zero_comp.symm)

/-- Pullback along `g` and then along `f` kills every morphism killed by pullback along
`f ≫ g`. -/
theorem upperStar_map_map_eq_zero {W Y Z : Scheme.{u}} (f : W ⟶ Y) (g : Y ⟶ Z)
    {M N : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Z) Ab.{u + 1}) (condensedRingObj Λ Z)}
    (a : M ⟶ N) (h : (f ≫ g)^*⟦Λ⟧.map a = 0) : (f)^*⟦Λ⟧.map ((g)^*⟦Λ⟧.map a) = 0 := by
  have hn := (CondensedRing.upperStarComp Λ f g).hom.naturality a
  rw [h, zero_comp, Functor.comp_map] at hn
  exact (Iso.cancel_iso_hom_left ((CondensedRing.upperStarComp Λ f g).app M) _ _).1
    (hn.symm.trans comp_zero.symm)

/-- Pullback along an isomorphism of schemes kills no nonzero morphism. -/
theorem eq_zero_of_upperStar_map_eq_zero_of_isIso {X Y : Scheme.{u}} (σ : Y ⟶ X) [IsIso σ]
    {M N : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X)}
    (a : M ⟶ N) (h : (σ)^*⟦Λ⟧.map a = 0) : a = 0 := by
  have h1 : (inv σ ≫ σ)^*⟦Λ⟧.map a = 0 := upperStar_comp_map_eq_zero Λ (inv σ) σ a h
  rw [IsIso.inv_hom_id] at h1
  have hn := (CondensedRing.upperStarId Λ X).hom.naturality a
  rw [h1, zero_comp, Functor.id_map] at hn
  exact (Iso.cancel_iso_hom_left ((CondensedRing.upperStarId Λ X).app M) _ _).1
    (hn.symm.trans comp_zero.symm)

/-- If the sections over `Y` of the unit `G ⟶ g_* g^* G` are injective, then pullback along `g`
kills no nonzero section `Λ_Y ⟶ G`. -/
theorem eq_zero_of_upperStar_map_eq_zero_of_injective {Y V : Scheme.{u}} (g : V ⟶ Y)
    (G : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1}) (condensedRingObj Λ Y))
    (hinj : Function.Injective ((condensedRingCoefficientSections Λ Y).map
      ((upperStarLowerStarAdjunction Λ g).unit.app G)).hom)
    (a : Mod.regular (condensedRingObj Λ Y) ⟶ G) (ha : (g)^*⟦Λ⟧.map a = 0) : a = 0 := by
  apply hinj
  refine Eq.trans ?_ (map_zero _).symm
  change a ≫ (upperStarLowerStarAdjunction Λ g).unit.app G = 0
  rw [← (upperStarLowerStarAdjunction Λ g).unit_naturality, ha, Functor.map_zero, comp_zero]

/-- Let `σ : Y ⟶ X` be an isomorphism, `j : U ⟶ X`, `g : V ⟶ Y` and `δ : V ⟶ U` with
`g ≫ σ = δ ≫ j`, and `σ^* M ≅ G`. If pullback along `g` kills no nonzero section of `G`, then
pullback along `j` kills no nonzero section of `M`. -/
theorem eq_zero_of_upperStar_map_eq_zero_of_transport {X Y U V : Scheme.{u}} (σ : Y ⟶ X)
    [IsIso σ] (j : U ⟶ X) (g : V ⟶ Y) (δ : V ⟶ U) (hσ : g ≫ σ = δ ≫ j)
    {M : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X)}
    {G : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1}) (condensedRingObj Λ Y)}
    (e : (σ)^*⟦Λ⟧.obj M ≅ G)
    (hG : ∀ b : Mod.regular (condensedRingObj Λ Y) ⟶ G, (g)^*⟦Λ⟧.map b = 0 → b = 0)
    (a : Mod.regular (condensedRingObj Λ X) ⟶ M) (ha : (j)^*⟦Λ⟧.map a = 0) : a = 0 := by
  apply eq_zero_of_upperStar_map_eq_zero_of_isIso Λ σ
  have h0 : (g)^*⟦Λ⟧.map ((σ)^*⟦Λ⟧.map a) = 0 := by
    apply upperStar_map_map_eq_zero
    rw [hσ]
    exact upperStar_comp_map_eq_zero Λ δ j a ha
  have h1 := hG ((CondensedRing.upperStarObjRegularIso Λ σ).inv ≫ (σ)^*⟦Λ⟧.map a ≫ e.hom) (by
    rw [Functor.map_comp, Functor.map_comp, h0, zero_comp, comp_zero])
  have h2 : (σ)^*⟦Λ⟧.map a ≫ e.hom = 0 :=
    (Iso.cancel_iso_inv_left _ _ _).1 (h1.trans comp_zero.symm)
  exact (Iso.cancel_iso_hom_right _ _ e).1 (h2.trans zero_comp.symm)

end Transport

section NoSectionKilled

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

/-- Pullback along `g : V ⟶ Y` kills no nonzero section of the module `M` on `Y`: every morphism
`b : Λ_Y ⟶ M` with `g^* b = 0` is zero. The module comes before the morphism, so that unification
against a hypothesis reads the base scheme off the module. -/
def UpperStarKillsNoSection {Y V : Scheme.{u}}
    (M : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1}) (condensedRingObj Λ Y))
    (g : V ⟶ Y) : Prop :=
  ∀ b : Mod.regular (condensedRingObj Λ Y) ⟶ M, (g)^*⟦Λ⟧.map b = 0 → b = 0

/-- Pullback along `g : V ⟶ Y` kills no nonzero section of the pullback `π^* N` along
`π : Y ⟶ Z` of a module `N` on `Z`. -/
def UpperStarKillsNoSectionOfPullback {Y Z V : Scheme.{u}} (π : Y ⟶ Z)
    (N : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Z) Ab.{u + 1}) (condensedRingObj Λ Z))
    (g : V ⟶ Y) : Prop :=
  UpperStarKillsNoSection Λ ((π)^*⟦Λ⟧.obj N) g

/-- If the sections over `Y` of the unit `G ⟶ g_* g^* G` are injective, then pullback along `g`
kills no nonzero section of `G`. -/
theorem upperStarKillsNoSection_of_injective {Y V : Scheme.{u}}
    (G : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1}) (condensedRingObj Λ Y))
    (g : V ⟶ Y)
    (hinj : Function.Injective ((condensedRingCoefficientSections Λ Y).map
      ((upperStarLowerStarAdjunction Λ g).unit.app G)).hom) :
    UpperStarKillsNoSection Λ G g :=
  eq_zero_of_upperStar_map_eq_zero_of_injective Λ g G hinj

/-- Killing no nonzero section is invariant under isomorphism of modules. -/
theorem UpperStarKillsNoSection.of_iso {Y V : Scheme.{u}}
    {M M' : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1})
      (condensedRingObj Λ Y)} (e : M ≅ M') {g : V ⟶ Y} (h : UpperStarKillsNoSection Λ M g) :
    UpperStarKillsNoSection Λ M' g := by
  intro b hb
  have h1 := h (b ≫ e.inv) (by rw [Functor.map_comp, hb, zero_comp])
  exact (Iso.cancel_iso_inv_right _ _ e).1 (h1.trans zero_comp.symm)

/-- Let `π₀ : Y ⟶ W`, `T : W ⟶ Z` and `B` a complex on `Z`. If pullback along `g : V ⟶ Y` kills
no nonzero section of the pullback of `𝓗ⁿB` along `π₀ ≫ T`, then it kills no nonzero section of
the pullback along `π₀` of `𝓗ⁿ(LT^* B)`. The base scheme of the hypothesis is written `id Y`, so
that unification reads it off `π₀` rather than off `g`. -/
theorem upperStarKillsNoSectionOfPullback_of_comp {V Y W Z : Scheme.{u}} (π₀ : Y ⟶ W)
    (T : W ⟶ Z)
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Z) Ab.{u + 1})
      (condensedRingObj Λ Z))) (n : ℤ) (g : V ⟶ Y)
    (h : UpperStarKillsNoSection Λ (Y := id Y)
      ((π₀ ≫ T)^*⟦Λ⟧.obj ((DerivedCategory.homologyFunctor _ n).obj B)) g) :
    UpperStarKillsNoSectionOfPullback Λ π₀
      ((DerivedCategory.homologyFunctor _ n).obj (L((T)^*⟦Λ⟧).obj B)) g :=
  UpperStarKillsNoSection.of_iso Λ ((CondensedRing.upperStarComp Λ π₀ T).app _ ≪≫
    (π₀)^*⟦Λ⟧.mapIso ((leftDerivedUpperStarHomologyIso Λ T n).app B)) h

/-- Let `σ : Y ⟶ X` be an isomorphism and `p : X ⟶ Z` with `σ ≫ p = π`, and let `j : U ⟶ X`,
`g : V ⟶ Y` and `δ : V ⟶ U` with `g ≫ σ = δ ≫ j`. If pullback along `g` kills no nonzero
section of `π^* 𝓗ⁿB`, then pullback along `j` kills no nonzero section of `𝓗ⁿ(Lp^* B)`. -/
theorem upperStarKillsNoSection_homology_of_transport {X Y Z U V : Scheme.{u}} (σ : Y ⟶ X)
    [IsIso σ] (p : X ⟶ Z) (π : Y ⟶ Z) (hp : σ ≫ p = π) (j : U ⟶ X) (g : V ⟶ Y) (δ : V ⟶ U)
    (hσ : g ≫ σ = δ ≫ j)
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Z) Ab.{u + 1})
      (condensedRingObj Λ Z))) (n : ℤ)
    (hG : UpperStarKillsNoSectionOfPullback Λ π ((DerivedCategory.homologyFunctor _ n).obj B) g) :
    UpperStarKillsNoSection Λ
      ((DerivedCategory.homologyFunctor _ n).obj (L((p)^*⟦Λ⟧).obj B)) j := by
  subst hp
  exact eq_zero_of_upperStar_map_eq_zero_of_transport Λ σ j g δ hσ
    ((σ)^*⟦Λ⟧.mapIso ((leftDerivedUpperStarHomologyIso Λ p n).app B).symm ≪≫
      (CondensedRing.upperStarComp Λ σ p).symm.app _) hG

end NoSectionKilled

section Sections

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

/-- A morphism of modules that is an isomorphism is injective. -/
theorem injective_hom_of_isIso {R : Type*} [Ring R] {M M' : ModuleCat R} (f : M ⟶ M')
    [IsIso f] : Function.Injective f.hom :=
  (ModuleCat.mono_iff_injective f).1 inferInstance

/-- A composite of injective morphisms of modules is injective. -/
theorem injective_comp_hom {R : Type*} [Ring R] {M M' M'' : ModuleCat R} (f : M ⟶ M')
    (f' : M' ⟶ M'') (hf : Function.Injective f.hom) (hf' : Function.Injective f'.hom) :
    Function.Injective (f ≫ f').hom := by
  rw [ModuleCat.hom_comp, LinearMap.coe_comp]
  exact hf'.comp hf

/-- Injectivity in cohomology of the image of a morphism is unchanged by replacing the functor
with an isomorphic one. -/
theorem injective_homology_map_of_natIso {C : Type*} [Category C]
    {Φ Ψ : C ⥤ DerivedCategory (ModuleCat.{u + 1} (MonObj.Γ Λ))} (α : Φ ≅ Ψ) {A A' : C}
    (φ : A ⟶ A') (n : ℤ)
    (h : Function.Injective ((DerivedCategory.homologyFunctor _ n).map (Ψ.map φ)).hom) :
    Function.Injective ((DerivedCategory.homologyFunctor _ n).map (Φ.map φ)).hom := by
  have hφ : Φ.map φ = α.hom.app A ≫ Ψ.map φ ≫ α.inv.app A' := by
    rw [← Category.assoc, ← α.hom.naturality, Category.assoc, Iso.hom_inv_id_app,
      Category.comp_id]
  rw [hφ, Functor.map_comp, Functor.map_comp]
  exact injective_comp_hom _ _
    (injective_hom_of_isIso ((DerivedCategory.homologyFunctor _ n).mapIso (α.app A)).hom)
    (injective_comp_hom _ _ h
      (injective_hom_of_isIso ((DerivedCategory.homologyFunctor _ n).mapIso (α.app A')).inv))

/-- Injectivity in cohomology of the derived sections of a morphism `v : K ⟶ G A` is unchanged by
composing it with the image `G e⁻¹` of the inverse of an isomorphism `e : A' ≅ A`. -/
theorem injective_homology_sections_comp_map_inv {X : Scheme.{u}} {𝒟 : Type*} [Category 𝒟]
    (G : 𝒟 ⥤ DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X)))
    {K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X))} {A A' : 𝒟} (v : K ⟶ G.obj A) (e : A' ≅ A) (n : ℤ)
    (h : Function.Injective ((DerivedCategory.homologyFunctor _ n).map
      ((condensedRingCoefficientSections Λ X).rightDerivedFunctor.map v)).hom) :
    Function.Injective ((DerivedCategory.homologyFunctor _ n).map
      ((condensedRingCoefficientSections Λ X).rightDerivedFunctor.map (v ≫ G.map e.inv))).hom := by
  rw [Functor.map_comp, Functor.map_comp]
  exact injective_comp_hom _ _ h
    (injective_hom_of_isIso ((DerivedCategory.homologyFunctor _ n).mapIso
      ((condensedRingCoefficientSections Λ X).rightDerivedFunctor.mapIso (G.mapIso e.symm))).hom)

/-- Derived coefficient sections are unchanged by pullback along a scheme isomorphism,
naturally in the complex. -/
def derivedCoefficientSectionsUpperStarNatIsoOfIsIso {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f] :
    L((f)^*⟦Λ⟧) ⋙ (condensedRingCoefficientSections Λ X).rightDerivedFunctor ≅
      (condensedRingCoefficientSections Λ Y).rightDerivedFunctor :=
  haveI := isIso_derivedUpperStarLowerStarAdjunction_unit_of_isIso Λ f
  (Functor.isoWhiskerLeft _ (rightDerivedLowerStarCompCoefficientSectionsIso Λ f)).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (asIso (derivedUpperStarLowerStarAdjunction Λ f).unit).symm _ ≪≫
    Functor.leftUnitor _

variable (κ : Type u) [Field κ] [Finite κ]

set_option maxHeartbeats 900000 in
/-- On the identity chart of the end trait of `κ`, the coefficient complex of the stalk of `Li^*`
at the geometric special point is, naturally, the derived coefficient sections over the chart. -/
def finiteFourierTargetPointSectionsIso :
    L(((traitNearbyModel (endStrictRingHom κ) (𝟙 (Spec (.of (endRing κ))))).i)^*⟦Λ⟧) ⋙
      L((finiteFourierTargetPoint κ)^*⟦Λ⟧) ⋙
      R((toSpecZ (Spec (.of (strictResidueRing κ))))_*⟦Λ⟧) ⋙
      (condensedRingCoefficientSections Λ specZ).rightDerivedFunctor ≅
    (condensedRingCoefficientSections Λ
      (strictChart (endStrictRingHom κ) (𝟙 (Spec (.of (endRing κ)))))).rightDerivedFunctor := by
  let N := traitNearbyModel (endStrictRingHom κ) (𝟙 (Spec (.of (endRing κ))))
  let x := finiteFourierTargetPoint κ
  let s := strictTraitSpecialPoint κ
  let q := finiteFourierTargetChartIso κ
  let t : Spec (.of (strictResidueRing κ)) ⟶
      strictChart (endStrictRingHom κ) (𝟙 (Spec (.of (endRing κ)))) := x ≫ N.i
  have hs : s ≫ q.inv = t := by
    have hq : t ≫ q.hom = s := finiteFourierTargetPoint_comp_chartIso κ
    rw [← hq, Category.assoc, q.hom_inv_id, Category.comp_id]
  let := (isField_strictResidueRing (k := κ)).toField
  have hC := isAlgClosed_endConstants κ
  have : IsAlgClosed (strictResidueRing κ) :=
    IsAlgClosed.of_ringEquiv (endConstants κ) _ (strictConstantsResidueEquiv κ)
  exact (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (leftDerivedUpperStarComp Λ x N.i).symm _ ≪≫
    Functor.isoWhiskerLeft _ (rightDerivedLowerStarCompCoefficientSectionsIso Λ
      (toSpecZ (Spec (.of (strictResidueRing κ))))) ≪≫
    Functor.isoWhiskerRight (leftDerivedUpperStarCompOfEq Λ hs) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (strictlyHenselianDerivedCoefficientSectionsIso Λ s
      (strictTraitSpecialPoint_closedPoint κ)) ≪≫
    derivedCoefficientSectionsUpperStarNatIsoOfIsIso Λ q.inv

end Sections

section IdentityChart

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  (κ : Type u) [Field κ]

local notation "f₀" => 𝟙 (Spec (CommRingCat.of (endRing κ)))

/-- The inclusion `X_η̄ ⟶ X` of the geometric generic fibre of the identity chart `X` of the end
trait of `κ`. -/
abbrev finiteFourierTargetGenericInclusion :
    traitNearbyGeneric (endStrictRingHom κ) f₀ ⟶ strictChart (endStrictRingHom κ) f₀ :=
  (traitNearbyModel (endStrictRingHom κ) f₀).j

/-- The morphism `Spec (endStrictRing κ) ⟶ Spec (endRing κ)` from the strict trait of `κ` to its
end trait, with source written `endStrictTrait κ`. -/
def endStrictTraitProjection : endStrictTrait κ ⟶ Spec (.of (endRing κ)) :=
  Spec.map (CommRingCat.ofHom (endStrictRingHom κ))

/-- The isomorphism of the identity chart with the strict trait lies over the end trait. -/
theorem finiteFourierTargetChartIso_hom_comp :
    (finiteFourierTargetChartIso κ).hom ≫ Spec.map (CommRingCat.ofHom (endStrictRingHom κ)) =
      strictChartProjection (endStrictRingHom κ) f₀ :=
  (pullback.condition (f := f₀) (g := Spec.map (CommRingCat.ofHom (endStrictRingHom κ)))).symm.trans
    (Category.comp_id _)

/-- The projection of the identity chart to the end trait, read through the isomorphism of the
chart with the strict trait. -/
theorem finiteFourierTargetChartIso_inv_comp :
    (finiteFourierTargetChartIso κ).inv ≫ strictChartProjection (endStrictRingHom κ) f₀ =
      endStrictTraitProjection κ := by
  have h : (finiteFourierTargetChartIso κ).inv ≫ strictChartProjection (endStrictRingHom κ) f₀ =
      Spec.map (CommRingCat.ofHom (endStrictRingHom κ)) := by
    rw [← finiteFourierTargetChartIso_hom_comp, Iso.inv_hom_id_assoc]
  exact h.trans rfl

/-- The geometric generic point of the strict trait, carried to the identity chart, factors
through the geometric generic fibre of the chart. -/
theorem fourierStrictGenericPoint_comp_chartIso_inv :
    fourierStrictGenericPoint κ ≫ (finiteFourierTargetChartIso κ).inv =
      (finiteFourierTargetGenericFibreIso κ).inv ≫ finiteFourierTargetGenericInclusion κ := by
  have hd : finiteFourierTargetGenericInclusion κ ≫ (finiteFourierTargetChartIso κ).hom =
      (finiteFourierTargetGenericFibreIso κ).hom ≫ fourierStrictGenericPoint κ :=
    finiteFourierTargetGenericFibreIso_comp κ
  rw [Iso.comp_inv_eq, Category.assoc, hd, Iso.inv_hom_id_assoc]

/-- Let `B` be a complex on the end trait of `κ`. If pullback to the geometric generic point of
the strict trait kills no nonzero section of the pullback of `𝓗⁻¹B` to the strict trait, then
pullback to the geometric generic fibre of the identity chart `X` kills no nonzero section of
`𝓗⁻¹` of the pullback of `B` to `X`. -/
theorem upperStarKillsNoSection_finiteFourierTargetGenericInclusion
    (B : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (Spec (.of (endRing κ)))) Ab.{u + 1})
      (condensedRingObj Λ (Spec (.of (endRing κ))))))
    (hG : UpperStarKillsNoSectionOfPullback Λ (endStrictTraitProjection κ)
      ((DerivedCategory.homologyFunctor _ (-1)).obj B) (fourierStrictGenericPoint κ)) :
    UpperStarKillsNoSection Λ ((DerivedCategory.homologyFunctor _ (-1)).obj
      (strictChartPullback Λ (endStrictRingHom κ) f₀ B)) (finiteFourierTargetGenericInclusion κ) :=
  upperStarKillsNoSection_homology_of_transport Λ (finiteFourierTargetChartIso κ).inv
    (strictChartProjection (endStrictRingHom κ) f₀) (endStrictTraitProjection κ)
    (finiteFourierTargetChartIso_inv_comp κ) (finiteFourierTargetGenericInclusion κ)
    (fourierStrictGenericPoint κ) (finiteFourierTargetGenericFibreIso κ).inv
    (fourierStrictGenericPoint_comp_chartIso_inv κ) B (-1) hG

set_option maxHeartbeats 800000 in
/-- Let `B` be a complex on the end trait of `κ` with cohomology in degrees `≥ -1`, pulled back to
the identity chart `X`. If pulling back to the geometric generic fibre of `X` kills no nonzero
section of `𝓗⁻¹`, then specialization at the geometric special point is injective in degree
`-1`. -/
theorem injective_homology_finiteFourierTargetSpecialization [Finite κ]
    (B : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (Spec (.of (endRing κ)))) Ab.{u + 1})
      (condensedRingObj Λ (Spec (.of (endRing κ)))))) [B.IsGE (-1)]
    (hB : UpperStarKillsNoSection Λ ((DerivedCategory.homologyFunctor _ (-1)).obj
      (strictChartPullback Λ (endStrictRingHom κ) f₀ B)) (finiteFourierTargetGenericInclusion κ)) :
    Function.Injective ((DerivedCategory.homologyFunctor _ (-1)).map
        (pointComplexMap Λ
          (L((finiteFourierTargetPoint κ)^*⟦Λ⟧).map
            (nearbySpecialization Λ (ι := endStrictRingHom κ) f₀ B)))).hom := by
  have : (strictChartPullback Λ (endStrictRingHom κ) f₀ B).IsGE (-1) :=
    isGE_leftDerivedUpperStar_obj Λ (strictChartProjection (endStrictRingHom κ) f₀) B (-1)
  have hcore := injective_homology_sections_unit Λ (finiteFourierTargetGenericInclusion κ)
    (strictChartPullback Λ (endStrictRingHom κ) f₀ B) hB
  dsimp only [nearbySpecialization, chartSpecialization,
    NearbyCyclesModel.twistSpecializationMap]
  refine injective_homology_map_of_natIso Λ (finiteFourierTargetPointSectionsIso Λ κ)
    _ (-1) ?_
  exact injective_homology_sections_comp_map_inv Λ _ _ _ (-1) hcore

end IdentityChart

local notation "Λ[" ℓ "]" => Profinite.padicAlgClRingObj ℓ

/-- A complex on a curve whose Weil realization is perverse has cohomology in degrees `≥ -1`. -/
theorem isGE_neg_one_of_isCurvePerverse (k : Type u) [Field k] [Fintype k] (ℓ : ℕ)
    [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)] (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom]
    [QuasiCompact X.hom] [IsSeparated X.hom] (F : Dᵇc(X.left)⟦Λ[ℓ]⟧)
    (hF : letI : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
      WeilComplex.IsCurvePerverse ((weilRealization k ℓ X).obj F)) :
    F.obj.IsGE (-1) := by
  rw [DerivedCategory.isGE_iff]
  intro i hi
  let : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
  have h1 := (isZero_homologySheaf_weilRealization_iff k ℓ X F i).1 (hF.2.1 i hi)
  let E := adicSheafEquivCondensedMod ℓ X.left
  exact (E.functor.map_isZero h1).of_iso (E.counitIso.app _).symm

/-- Injectivity of the restriction of sections of `𝓗⁻¹F` from the strict trait to its geometric
generic point gives the injectivity in degree `-1` of specialization at the geometric special
point. -/
theorem perverseFiniteTraitSpecializationInjective_of_sections
    (hc : PerverseStrictTraitSectionsInjectiveStatement.{u}) :
    PerverseFiniteTraitSpecializationInjectiveStatement.{u} := by
  intro k _ _ ℓ _ _ κ _ _ _ a F hF
  have : F.obj.IsGE (-1) := isGE_neg_one_of_isCurvePerverse k ℓ (fourierLine k) F hF
  have : (L((finiteFourierTargetTrait k κ a)^*⟦Λ[ℓ]⟧).obj F.obj).IsGE (-1) :=
    isGE_leftDerivedUpperStar_obj Λ[ℓ] (finiteFourierTargetTrait k κ a) F.obj (-1)
  -- The base scheme is fixed to `endStrictTrait κ`, the form in the adjunction of `hc`.
  have h₁ := upperStarKillsNoSection_of_injective Λ[ℓ] (Y := endStrictTrait κ) _ _
    (hc k ℓ κ a F hF)
  have h₂ := upperStarKillsNoSectionOfPullback_of_comp Λ[ℓ] _ _ _ _ _ h₁
  have h₃ : UpperStarKillsNoSectionOfPullback Λ[ℓ] (endStrictTraitProjection κ) _
      (fourierStrictGenericPoint κ) := h₂
  exact injective_homology_finiteFourierTargetSpecialization Λ[ℓ] κ _
    (upperStarKillsNoSection_finiteFourierTargetGenericInclusion Λ[ℓ] κ _ h₃)

/-- **Concentration of the finite-trait vanishing cycles in degree `-1`, from the injectivity of
the restriction of sections of `𝓗⁻¹`.** -/
theorem perverseFiniteTraitVanishingDegreeSectionsReduction :
    PerverseFiniteTraitVanishingDegreeSectionsReductionStatement.{u} := fun hc ↦
  perverseFiniteTraitVanishingDegreeReduction
    (perverseFiniteTraitSpecializationInjective_of_sections hc)

end Langlands.Henniart.Laumon
