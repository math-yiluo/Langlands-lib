import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

/-! # Singleton components of normalized derived comparisons -/

noncomputable section

universe w₁ w₂ w₃

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace Langlands.Geometry.DerivedSingletonComparison

variable {C₁ : Type*} [Category* C₁] [Abelian C₁] [HasDerivedCategory.{w₁} C₁]
  {C₂ : Type*} [Category* C₂] [Abelian C₂] [HasDerivedCategory.{w₂} C₂]
  {C₃ : Type*} [Category* C₃] [Abelian C₃] [HasDerivedCategory.{w₃} C₃]

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-- An identity comparison normalized on complexes agrees on singletons with the
ordinary comparison under the singleton isomorphism. -/
theorem identity_hom_app_single (L : C₁ ⥤ C₁) [L.Additive]
    [PreservesFiniteLimits L] [PreservesFiniteColimits L] (e : L ≅ 𝟭 C₁)
    (d : L.mapDerivedCategory ≅ 𝟭 _)
    (hnorm : ∀ K : CochainComplex C₁ ℤ, d.hom.app (DerivedCategory.Q.obj K) =
      L.mapDerivedCategoryFactors.hom.app K ≫ DerivedCategory.Q.map
        ((NatIso.mapHomologicalComplex e (.up ℤ) ≪≫
          Functor.mapHomologicalComplexIdIso C₁ (.up ℤ)).hom.app K)) (n : ℤ) (A : C₁) :
    d.hom.app ((DerivedCategory.singleFunctor C₁ n).obj A) =
      (L.mapDerivedCategorySingleFunctor n).hom.app A ≫
        (DerivedCategory.singleFunctor C₁ n).map (e.hom.app A) := by
  have hi := (singleMapHomologicalComplex (𝟭 C₁) (.up ℤ) n).hom.naturality
    (e.hom.app A)
  dsimp only [Functor.comp_map, Functor.comp_obj, Functor.id_obj, Functor.id_map] at hi
  simp [← DerivedCategory.Q_obj_single_obj, hnorm,
    NatIso.mapHomologicalComplex, ← DerivedCategory.Q_map_single_map,
    CochainComplex.singleFunctor,
    Functor.mapDerivedCategorySingleFunctor_hom_app,
    DerivedCategory.singleFunctorIsoCompQ_hom_app,
    DerivedCategory.singleFunctorIsoCompQ_inv_app,
    natTransMapHomologicalComplex_app_single_obj,
    ← singleMapHomologicalComplex_id_hom_app, ← Functor.map_comp]
  rw [hi]
  simp

/-- A composition comparison normalized on complexes specializes on singletons
through the ordinary comparison of the three exact functors. -/
theorem comp_hom_app_single (L : C₁ ⥤ C₂) (M : C₂ ⥤ C₃) (N : C₁ ⥤ C₃)
    [L.Additive] [M.Additive] [N.Additive]
    [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    [PreservesFiniteLimits M] [PreservesFiniteColimits M]
    [PreservesFiniteLimits N] [PreservesFiniteColimits N] (e : L ⋙ M ≅ N)
    (d : L.mapDerivedCategory ⋙ M.mapDerivedCategory ≅ N.mapDerivedCategory)
    (hnorm : ∀ K : CochainComplex C₁ ℤ, d.hom.app (DerivedCategory.Q.obj K) =
      M.mapDerivedCategory.map (L.mapDerivedCategoryFactors.hom.app K) ≫
        M.mapDerivedCategoryFactors.hom.app ((L.mapHomologicalComplex _).obj K) ≫
        DerivedCategory.Q.map ((Functor.mapHomologicalComplexCompIso e (.up ℤ)).hom.app K) ≫
        N.mapDerivedCategoryFactors.inv.app K) (n : ℤ) (A : C₁) :
    d.hom.app ((DerivedCategory.singleFunctor C₁ n).obj A) ≫
      (N.mapDerivedCategorySingleFunctor n).hom.app A =
        M.mapDerivedCategory.map ((L.mapDerivedCategorySingleFunctor n).hom.app A) ≫
        (M.mapDerivedCategorySingleFunctor n).hom.app (L.obj A) ≫
        (DerivedCategory.singleFunctor C₃ n).map (e.hom.app A) := by
  simp only [← DerivedCategory.Q_obj_single_obj, hnorm,
    Functor.mapDerivedCategorySingleFunctor_hom_app,
    DerivedCategory.singleFunctorIsoCompQ_hom_app,
    DerivedCategory.singleFunctorIsoCompQ_inv_app, Category.comp_id,
    Functor.map_comp, Category.assoc]
  dsimp only [CochainComplex.singleFunctor,
    Functor.mapHomologicalComplexCompIso, NatIso.mapHomologicalComplex]
  simp only [DerivedCategory.Q_obj_single_obj, Functor.comp_obj,
    natTransMapHomologicalComplex_app_single_obj,
    singleMapHomologicalComplex_comp_hom_app, Category.assoc,
    CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id_app_assoc,
    ← Functor.map_comp, Iso.inv_hom_id_app, Category.comp_id,
    ← DerivedCategory.Q_map_single_map]
  simp only [Functor.mapHomologicalComplexCompIso, NatIso.mapHomologicalComplex,
    Iso.refl_inv, NatTrans.mapHomologicalComplex_id, NatTrans.id_app]
  have hn := M.mapDerivedCategoryFactors.hom.naturality
    ((singleMapHomologicalComplex L (.up ℤ) n).hom.app A)
  dsimp only [Functor.comp_map] at hn
  rw [reassoc_of% hn, Functor.map_comp]
  erw [DerivedCategory.Q.map_id]
  simp only [Category.id_comp, Functor.map_comp]

end Langlands.Geometry.DerivedSingletonComparison
