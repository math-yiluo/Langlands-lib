import WeilConjectures.CategoryTheory.ModuleObjects.DerivedExtendScalarsIhomProjection
import WeilConjectures.CategoryTheory.ModuleObjects.DerivedExtendScalarsAdjunctionQh
import WeilConjectures.CategoryTheory.LaxComplex.CanonicalTensorComplex
import WeilConjectures.CategoryTheory.ModuleObjects.ExtendScalarsMonoidalComp
import WeilConjectures.Algebra.Homology.HomotopyCategory.MapMonoidal
import Langlands.CategoryTheory.DerivedTensoratorOnComplexes

/-!
# The lax monoidal structure of derived restriction of scalars

For a morphism `φ : R ⟶ S` of commutative monoid objects, derived restriction of scalars
`D(comap φ)` is right adjoint to the monoidal derived extension of scalars, hence lax monoidal by
doctrinal adjunction (`derivedComapLaxMonoidal`). On images of complexes its tensorator is the
image of the canonical lax tensorator of restriction of scalars on complexes
(`derivedComapLaxMonoidal_μ_Q`).
-/

noncomputable section

universe v u v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory Limits Functor.OplaxMonoidal Functor.LaxMonoidal

namespace Langlands.DerivedTensorCone

section Generic

variable {𝒞 : Type u₁} [Category.{v₁} 𝒞] [MonoidalCategory 𝒞]
  {𝒟 : Type u₂} [Category.{v₂} 𝒟] [MonoidalCategory 𝒟]
  {F : 𝒞 ⥤ 𝒟} {G : 𝒟 ⥤ 𝒞} (adj : F ⊣ G) [F.OplaxMonoidal]

/-- The tensorator of the right adjoint `G`, lax monoidal by doctrinal adjunction, is the
projection morphism followed by `G` of the counit in the second variable. -/
theorem rightAdjointLaxMonoidal_μ_eq_projectionMorphism (A A' : 𝒟) :
    letI := adj.rightAdjointLaxMonoidal
    μ G A A' = adj.projectionMorphism A (G.obj A') ≫ G.map (A ◁ adj.counit.app A') := by
  let := adj.rightAdjointLaxMonoidal
  rw [Adjunction.rightAdjointLaxMonoidal_μ, Adjunction.projectionMorphism,
    ← Adjunction.homEquiv_naturality_right, Category.assoc, MonoidalCategory.tensorHom_def]
  rfl

/-- For a monoidal adjunction, the tensorator of the right adjoint is the projection morphism
followed by the right adjoint of the counit in the second variable. -/
theorem μ_eq_projectionMorphism [G.LaxMonoidal] [adj.IsMonoidal] (A A' : 𝒟) :
    μ G A A' = adj.projectionMorphism A (G.obj A') ≫ G.map (A ◁ adj.counit.app A') := by
  rw [Adjunction.IsMonoidal.leftAdjoint_μ (adj := adj), Adjunction.projectionMorphism,
    ← Adjunction.homEquiv_naturality_right, Category.assoc, MonoidalCategory.tensorHom_def,
    Adjunction.homEquiv_unit]
  rfl

end Generic

section GenericQh

variable {DS : Type*} [Category DS] [MonoidalCategory DS]
  {DR : Type*} [Category DR] [MonoidalCategory DR]
  {HS : Type*} [Category HS] [MonoidalCategory HS]
  {HR : Type*} [Category HR] [MonoidalCategory HR]
  {F : DR ⥤ DS} {Rr : DS ⥤ DR} (adj : F ⊣ Rr) [F.OplaxMonoidal]
  {Eh : HR ⥤ HS} {Gh : HS ⥤ HR} (adjh : Eh ⊣ Gh) [Eh.OplaxMonoidal]
  {Qs : HS ⥤ DS} {Qr : HR ⥤ DR} [Qs.LaxMonoidal] [Qr.LaxMonoidal]
  (γ : Qs ⋙ Rr ≅ Gh ⋙ Qr) (c : Qr ⋙ F ⟶ Eh ⋙ Qs)

/-- Let `F ⊣ Rr` and `Eh ⊣ Gh` be adjunctions with oplax monoidal left adjoints, related by
lax monoidal functors `Qs`, `Qr`, an isomorphism `γ : Qs ⋙ Rr ≅ Gh ⋙ Qr` and a transformation
`c : Qr ⋙ F ⟶ Eh ⋙ Qs`. If the counits and the projection morphisms correspond through these
data, then the tensorator of `Rr`, lax monoidal by doctrinal adjunction, on images of `Qs`
corresponds to the projection morphism of `Eh ⊣ Gh` followed by `Gh` of the counit. -/
theorem rightAdjointLaxMonoidal_μ_obj_comp_of_projectionMorphism
    (hε : ∀ M : HS, F.map (γ.inv.app M) ≫ adj.counit.app (Qs.obj M) =
      c.app (Gh.obj M) ≫ Qs.map (adjh.counit.app M))
    (hP : ∀ (Z : HS) (P : HR), (γ.inv.app Z ▷ Qr.obj P) ≫
      adj.projectionMorphism (Qs.obj Z) (Qr.obj P) ≫
        Rr.map (Qs.obj Z ◁ c.app P ≫ μ Qs Z (Eh.obj P)) ≫ γ.hom.app (Z ⊗ Eh.obj P) =
      μ Qr (Gh.obj Z) P ≫ Qr.map (adjh.projectionMorphism Z P))
    (Z Z' : HS) :
    letI := adj.rightAdjointLaxMonoidal
    μ Rr (Qs.obj Z) (Qs.obj Z') ≫ Rr.map (μ Qs Z Z') ≫ γ.hom.app (Z ⊗ Z') =
      (γ.hom.app Z ⊗ₘ γ.hom.app Z') ≫ μ Qr (Gh.obj Z) (Gh.obj Z') ≫
        Qr.map (adjh.projectionMorphism Z (Gh.obj Z') ≫ Gh.map (Z ◁ adjh.counit.app Z')) := by
  let := adj.rightAdjointLaxMonoidal
  have hπ : Rr.obj (Qs.obj Z) ◁ γ.inv.app Z' ≫
      adj.projectionMorphism (Qs.obj Z) (Rr.obj (Qs.obj Z')) =
      adj.projectionMorphism (Qs.obj Z) (Qr.obj (Gh.obj Z')) ≫
        Rr.map (Qs.obj Z ◁ F.map (γ.inv.app Z')) :=
    adj.projectionMorphism_natural_right _ _
  have hπ' : adj.projectionMorphism (Qs.obj Z) (Rr.obj (Qs.obj Z')) =
      Rr.obj (Qs.obj Z) ◁ γ.hom.app Z' ≫ adj.projectionMorphism (Qs.obj Z) (Qr.obj (Gh.obj Z')) ≫
        Rr.map (Qs.obj Z ◁ F.map (γ.inv.app Z')) := by
    rw [← hπ, ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.hom_inv_id_app,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
  have hP' : adj.projectionMorphism (Qs.obj Z) (Qr.obj (Gh.obj Z')) ≫
      Rr.map (Qs.obj Z ◁ c.app (Gh.obj Z') ≫ μ Qs Z (Eh.obj (Gh.obj Z'))) ≫
        γ.hom.app (Z ⊗ Eh.obj (Gh.obj Z')) =
      (γ.hom.app Z ▷ Qr.obj (Gh.obj Z')) ≫ μ Qr (Gh.obj Z) (Gh.obj Z') ≫
        Qr.map (adjh.projectionMorphism Z (Gh.obj Z')) := by
    rw [← hP, ← MonoidalCategory.comp_whiskerRight_assoc, Iso.hom_inv_id_app,
      MonoidalCategory.id_whiskerRight, Category.id_comp]
  have hnat := γ.hom.naturality (Z ◁ adjh.counit.app Z')
  simp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj] at hnat
  calc μ Rr (Qs.obj Z) (Qs.obj Z') ≫ Rr.map (μ Qs Z Z') ≫ γ.hom.app (Z ⊗ Z')
    _ = Rr.obj (Qs.obj Z) ◁ γ.hom.app Z' ≫
          adj.projectionMorphism (Qs.obj Z) (Qr.obj (Gh.obj Z')) ≫
          Rr.map (Qs.obj Z ◁ (F.map (γ.inv.app Z') ≫ adj.counit.app (Qs.obj Z')) ≫
            μ Qs Z Z') ≫ γ.hom.app (Z ⊗ Z') := by
        rw [rightAdjointLaxMonoidal_μ_eq_projectionMorphism, hπ']
        simp only [Category.assoc, Functor.map_comp, MonoidalCategory.whiskerLeft_comp]
    _ = Rr.obj (Qs.obj Z) ◁ γ.hom.app Z' ≫
          adj.projectionMorphism (Qs.obj Z) (Qr.obj (Gh.obj Z')) ≫
          Rr.map (Qs.obj Z ◁ c.app (Gh.obj Z') ≫ μ Qs Z (Eh.obj (Gh.obj Z'))) ≫
          Rr.map (Qs.map (Z ◁ adjh.counit.app Z')) ≫ γ.hom.app (Z ⊗ Z') := by
        rw [hε, MonoidalCategory.whiskerLeft_comp, Category.assoc]
        erw [μ_natural_right]
        simp only [Functor.map_comp, Category.assoc]
    _ = Rr.obj (Qs.obj Z) ◁ γ.hom.app Z' ≫
          (adj.projectionMorphism (Qs.obj Z) (Qr.obj (Gh.obj Z')) ≫
            Rr.map (Qs.obj Z ◁ c.app (Gh.obj Z') ≫ μ Qs Z (Eh.obj (Gh.obj Z'))) ≫
            γ.hom.app (Z ⊗ Eh.obj (Gh.obj Z'))) ≫
          Qr.map (Gh.map (Z ◁ adjh.counit.app Z')) := by
        rw [hnat]
        simp only [Category.assoc]
    _ = _ := by
        rw [hP', MonoidalCategory.tensorHom_def']
        simp only [Category.assoc, Functor.map_comp]
        rfl

end GenericQh

section Derived

variable {C : Type u} [Category.{v + 1} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [SymmetricCategory C] [MonoidalClosed C] [IsGrothendieckAbelian.{v + 1} C]
  [Abelian.HasFunctorialFlatResolution C]
  {R S : C} [MonObj R] [MonObj S] [IsCommMonObj R] [IsCommMonObj S] (φ : R ⟶ S) [IsMonHom φ]

/-- The lax monoidal structure of the derived restriction of scalars `D(comap φ)`, right adjoint
to the monoidal derived extension of scalars, by doctrinal adjunction. -/
@[instance_reducible]
def derivedComapLaxMonoidal :
    ((Mod.comap φ : CategoryTheory.Mod C S ⥤ CategoryTheory.Mod C R)).mapDerivedCategory.LaxMonoidal :=
  letI := Mod.extendScalarsMonoidal φ
  letI := (Mod.extendScalars φ).leftDerivedFunctorMonoidal
  (Mod.derivedExtendMapDerivedCategoryAdjunction φ).rightAdjointLaxMonoidal

/-- The tensorator of the derived restriction of scalars on images of objects of the homotopy
categories is the projection morphism of the adjunction induced on homotopy categories followed
by the restriction of the counit in the second variable. -/
theorem derivedComapLaxMonoidal_μ_Qh (Z Z' : HomotopyCategory (Mod C S) (ComplexShape.up ℤ)) :
    letI := Mod.extendScalarsMonoidal φ
    letI := derivedComapLaxMonoidal φ
    μ (Mod.comap φ).mapDerivedCategory (DerivedCategory.Qh.obj Z) (DerivedCategory.Qh.obj Z') ≫
        (Mod.comap φ).mapDerivedCategory.map (μ DerivedCategory.Qh Z Z') ≫
        (Mod.comap φ).mapDerivedCategoryFactorsh.hom.app (Z ⊗ Z') =
      ((Mod.comap φ).mapDerivedCategoryFactorsh.hom.app Z ⊗ₘ
          (Mod.comap φ).mapDerivedCategoryFactorsh.hom.app Z') ≫
        μ DerivedCategory.Qh (((Mod.comap φ).mapHomotopyCategory (ComplexShape.up ℤ)).obj Z)
          (((Mod.comap φ).mapHomotopyCategory (ComplexShape.up ℤ)).obj Z') ≫
        DerivedCategory.Qh.map
          (((Mod.extendRestrictAdjunction φ).mapHomotopyCategory
              (ComplexShape.up ℤ)).projectionMorphism Z
              (((Mod.comap φ).mapHomotopyCategory (ComplexShape.up ℤ)).obj Z') ≫
            ((Mod.comap φ).mapHomotopyCategory (ComplexShape.up ℤ)).map
              (Z ◁ ((Mod.extendRestrictAdjunction φ).mapHomotopyCategory
                (ComplexShape.up ℤ)).counit.app Z')) := by
  let := Mod.extendScalarsMonoidal φ
  let := (Mod.extendScalars φ).leftDerivedFunctorMonoidal
  exact rightAdjointLaxMonoidal_μ_obj_comp_of_projectionMorphism
    (Mod.derivedExtendMapDerivedCategoryAdjunction φ)
    ((Mod.extendRestrictAdjunction φ).mapHomotopyCategory (ComplexShape.up ℤ))
    (Mod.comap φ : CategoryTheory.Mod C S ⥤ CategoryTheory.Mod C R).mapDerivedCategoryFactorsh
    (Mod.extendScalars φ).leftDerivedFunctorCounit
    (Mod.derivedExtendMapDerivedCategoryAdjunction_counit_app_Qh φ)
    (Mod.derivedProjectionMorphism_Qh_obj φ) Z Z'

omit [Abelian.HasFunctorialFlatResolution C] in
/-- On complexes, the projection morphism of the adjunction induced by extension and
restriction of scalars, followed by the restriction of the counit in the second variable, is the
canonical lax tensorator of restriction of scalars on complexes. -/
theorem mapHomologicalComplex_projectionMorphism_comp_counit
    (K P : CochainComplex (CategoryTheory.Mod C S) ℤ) :
    letI := Mod.comapLaxMonoidal φ
    letI := Mod.extendScalarsMonoidal φ
    ((Mod.extendRestrictAdjunction φ).mapHomologicalComplex (ComplexShape.up ℤ)).projectionMorphism
        K (((Mod.comap φ : CategoryTheory.Mod C S ⥤ CategoryTheory.Mod C R).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj P) ≫
      ((Mod.comap φ : CategoryTheory.Mod C S ⥤ CategoryTheory.Mod C R).mapHomologicalComplex
          (ComplexShape.up ℤ)).map
        (K ◁ ((Mod.extendRestrictAdjunction φ).mapHomologicalComplex
          (ComplexShape.up ℤ)).counit.app P) =
    Functor.LaxComplex.chainTensor (Mod.comap φ : CategoryTheory.Mod C S ⥤ CategoryTheory.Mod C R)
      K P := by
  let := Mod.comapLaxMonoidal φ
  let := Mod.extendScalarsMonoidal φ
  have := Mod.isMonoidal_extendRestrictAdjunction φ
  ext n : 1
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q h
  have hw : HomologicalComplex.ιTensorObj K
        (((Mod.extendScalars φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (((Mod.comap φ : CategoryTheory.Mod C S ⥤ CategoryTheory.Mod C R).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj P)) p q n h ≫
      (K ◁ ((Mod.extendRestrictAdjunction φ).mapHomologicalComplex
          (ComplexShape.up ℤ)).counit.app P).f n =
      K.X p ◁ (Mod.extendRestrictAdjunction φ).counit.app (P.X q) ≫
        HomologicalComplex.ιTensorObj K P p q n h := by
    erw [HomologicalComplex.ι_mapBifunctorMap]
    simp
  erw [HomologicalComplex.comp_f,
    reassoc_of% (Mod.ιTensorObj_mapHomologicalComplex_projectionMorphism_f φ K _ p q n h),
    Functor.LaxComplex.ιTensorObj_chainTensor_f]
  have hw' := congrArg (Mod.comap φ : CategoryTheory.Mod C S ⥤ CategoryTheory.Mod C R).map hw
  rw [Functor.map_comp, Functor.map_comp] at hw'
  rw [Functor.mapHomologicalComplex_map_f]
  erw [hw']
  have hm : Mod.projectionHom φ (K.X p)
        ((Mod.comap φ : CategoryTheory.Mod C S ⥤ CategoryTheory.Mod C R).obj (P.X q)) ≫
      (Mod.comap φ : CategoryTheory.Mod C S ⥤ CategoryTheory.Mod C R).map
        (K.X p ◁ (Mod.extendRestrictAdjunction φ).counit.app (P.X q)) =
      μ (Mod.comap φ : CategoryTheory.Mod C S ⥤ CategoryTheory.Mod C R) (K.X p) (P.X q) := by
    rw [← Mod.extendRestrictAdjunction_projectionMorphism]
    exact (μ_eq_projectionMorphism (Mod.extendRestrictAdjunction φ) _ _).symm
  erw [reassoc_of% hm]

/-- The tensorator of the derived restriction of scalars on images of two complexes is, modulo
the comparison isomorphisms, the image of the canonical lax tensorator of restriction of scalars
on complexes. -/
theorem derivedComapLaxMonoidal_μ_Q (K P : CochainComplex (CategoryTheory.Mod C S) ℤ) :
    letI := Mod.comapLaxMonoidal φ
    letI := derivedComapLaxMonoidal φ
    letI := Functor.LaxComplex.mapCochainComplexLax
      (Mod.comap φ : CategoryTheory.Mod C S ⥤ CategoryTheory.Mod C R)
    μ (Mod.comap φ : CategoryTheory.Mod C S ⥤ CategoryTheory.Mod C R).mapDerivedCategory
        (DerivedCategory.Q.obj K) (DerivedCategory.Q.obj P) ≫
      (Mod.comap φ : CategoryTheory.Mod C S ⥤ CategoryTheory.Mod C R).mapDerivedCategory.map
        (μ DerivedCategory.Q K P) ≫
      (Mod.comap φ : CategoryTheory.Mod C S ⥤ CategoryTheory.Mod C R).mapDerivedCategoryFactors.hom.app
        (K ⊗ P) =
    ((Mod.comap φ : CategoryTheory.Mod C S ⥤
          CategoryTheory.Mod C R).mapDerivedCategoryFactors.hom.app K ⊗ₘ
        (Mod.comap φ : CategoryTheory.Mod C S ⥤
          CategoryTheory.Mod C R).mapDerivedCategoryFactors.hom.app P) ≫
      μ DerivedCategory.Q
        (((Mod.comap φ : CategoryTheory.Mod C S ⥤ CategoryTheory.Mod C R).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj K)
        (((Mod.comap φ : CategoryTheory.Mod C S ⥤ CategoryTheory.Mod C R).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj P) ≫
      DerivedCategory.Q.map
        (μ ((Mod.comap φ : CategoryTheory.Mod C S ⥤ CategoryTheory.Mod C R).mapHomologicalComplex
          (ComplexShape.up ℤ)) K P) := by
  let := Mod.comapLaxMonoidal φ
  let := Mod.extendScalarsMonoidal φ
  have hγ (X : CochainComplex (CategoryTheory.Mod C S) ℤ) :
      (Mod.comap φ : CategoryTheory.Mod C S ⥤
          CategoryTheory.Mod C R).mapDerivedCategoryFactorsh.hom.app
        ((HomotopyCategory.quotient _ _).obj X) =
      (Mod.comap φ : CategoryTheory.Mod C S ⥤
          CategoryTheory.Mod C R).mapDerivedCategoryFactors.hom.app X := by
    rw [Functor.mapDerivedCategoryFactorsh_hom_app]
    have h₁ : (DerivedCategory.quotientCompQhIso (CategoryTheory.Mod C S)).hom.app X = 𝟙 _ := rfl
    have h₂ : (DerivedCategory.quotientCompQhIso (CategoryTheory.Mod C R)).inv.app
        (((Mod.comap φ : CategoryTheory.Mod C S ⥤ CategoryTheory.Mod C R).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj X) = 𝟙 _ := rfl
    have h₃ : ((Mod.comap φ : CategoryTheory.Mod C S ⥤
        CategoryTheory.Mod C R).mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv.app X =
        𝟙 _ := rfl
    rw [h₁, h₂, h₃]
    erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp,
      Category.id_comp, Category.comp_id]
  have h2 : ((Mod.extendRestrictAdjunction φ).mapHomotopyCategory
        (ComplexShape.up ℤ)).projectionMorphism ((HomotopyCategory.quotient _ _).obj K)
        (((Mod.comap φ : CategoryTheory.Mod C S ⥤ CategoryTheory.Mod C R).mapHomotopyCategory
          (ComplexShape.up ℤ)).obj ((HomotopyCategory.quotient _ _).obj P)) ≫
      ((Mod.comap φ : CategoryTheory.Mod C S ⥤ CategoryTheory.Mod C R).mapHomotopyCategory
          (ComplexShape.up ℤ)).map
        ((HomotopyCategory.quotient _ _).obj K ◁
          ((Mod.extendRestrictAdjunction φ).mapHomotopyCategory (ComplexShape.up ℤ)).counit.app
            ((HomotopyCategory.quotient _ _).obj P)) =
      (HomotopyCategory.quotient _ _).map (Functor.LaxComplex.chainTensor
        (Mod.comap φ : CategoryTheory.Mod C S ⥤ CategoryTheory.Mod C R) K P) := by
    rw [← mapHomologicalComplex_projectionMorphism_comp_counit, Functor.map_comp]
    erw [Mod.mapHomotopyCategory_projectionMorphism_quotient,
      Adjunction.mapHomotopyCategory_counit_app_quotient,
      ← HomotopyCategory.MonoidalCategory.quotient_map_whiskerLeft']
    rfl
  have h1 := derivedComapLaxMonoidal_μ_Qh φ ((HomotopyCategory.quotient _ _).obj K)
    ((HomotopyCategory.quotient _ _).obj P)
  erw [h2, Langlands.DerivedTensorCone.Qh_map_quotient_map, hγ, hγ, hγ] at h1
  rw [Langlands.DerivedTensorCone.μ_Q_eq_μ_Qh, Langlands.DerivedTensorCone.μ_Q_eq_μ_Qh]
  exact h1

end Derived

end Langlands.DerivedTensorCone
