import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.UpperStarUnitCoherence

/-!
# Morphisms out of derived functors of complexes in degree zero

For an exact functor `F : C₁ ⥤ C₂` of abelian categories and a morphism `φ : F A ⟶ B`, the
morphism `L(F)(A[0]) ⟶ B[0]` of derived categories (`leftDerivedSingleHom F φ`) is the counit
of the left derived functor followed by the morphism induced by `φ` in degree zero
(`CategoryTheory.Functor.mapHomotopyCategorySingleHom` of weil-conjectures). This module proves
its calculus: composition with morphisms of degree-zero complexes on either side, compatibility
with the isomorphism `L(F) ≅ L(G) ⋙ L(H)` induced by `F ≅ G ⋙ H`, and invertibility when `φ` is
invertible. As a consequence, the derived functor `L(H)` acts on a morphism `u : U[0] ⟶ L(G)(A[0])`
coming from `w : U ⟶ G A` in degree zero as `H` acts on `w`
(`leftDerivedFunctorFactorIso_inv_app_single`).
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory DerivedCategory

open scoped CategoryTheory.Functor CategoryTheory.Obj

namespace Langlands.CategoryTheory

section Derived

variable {C₁ C₂ C₃ : Type*} [Category C₁] [Category C₂] [Category C₃]
  [Abelian C₁] [Abelian C₂] [Abelian C₃]
  [HasDerivedCategory C₁] [HasDerivedCategory C₂] [HasDerivedCategory C₃]
  [MonoidalCategory C₁] [MonoidalPreadditive C₁] [HasCountableCoproducts C₁]
  [HasColimitsOfShape ℤ C₁] [HasExactColimitsOfShape ℤ C₁]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ C₁), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C₁), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C₁), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [∀ (X : C₁), PreservesColimitsOfShape ℤ ((curriedTensor C₁).obj X)]
  [∀ (X : C₁), PreservesColimitsOfShape ℤ ((curriedTensor C₁).flip.obj X)]
  [Abelian.HasFunctorialFlatResolution C₁]

/-- The morphism `L(F)(A[0]) ⟶ B[0]` induced by `φ : F A ⟶ B` for an exact functor `F`: the
counit of the left derived functor, followed by the morphism induced by `φ` in degree zero. -/
def leftDerivedSingleHom (F : C₁ ⥤ C₂) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] {A : C₁} {B : C₂} (φ : F.obj A ⟶ B) :
    F.leftDerivedFunctor.obj (Qh.obj ((HomotopyCategory.quotient C₁ (.up ℤ)).obj
        ((HomologicalComplex.single C₁ (.up ℤ) 0).obj A))) ⟶
      Qh.obj ((HomotopyCategory.quotient C₂ (.up ℤ)).obj
        ((HomologicalComplex.single C₂ (.up ℤ) 0).obj B)) :=
  F.leftDerivedFunctorCounit.app _ ≫ Qh.map (F.mapHomotopyCategorySingleHom φ)

variable (F : C₁ ⥤ C₂) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- Composing `leftDerivedSingleHom F φ` with a morphism `v[0]` of degree-zero complexes. -/
theorem leftDerivedSingleHom_comp {A : C₁} {B B' : C₂} (φ : F.obj A ⟶ B) (v : B ⟶ B') :
    leftDerivedSingleHom F φ ≫ Qh.map ((HomotopyCategory.quotient C₂ (.up ℤ)).map
        ((HomologicalComplex.single C₂ (.up ℤ) 0).map v)) =
      leftDerivedSingleHom F (φ ≫ v) := by
  simp only [leftDerivedSingleHom, Functor.mapHomotopyCategorySingleHom, Category.assoc,
    Functor.map_comp]

/-- Precomposing `leftDerivedSingleHom F ψ` with `L(F)` of a morphism `w[0]` of degree-zero
complexes. -/
theorem map_single_comp_leftDerivedSingleHom {A A' : C₁} {B : C₂} (w : A ⟶ A')
    (ψ : F.obj A' ⟶ B) :
    F.leftDerivedFunctor.map (Qh.map ((HomotopyCategory.quotient C₁ (.up ℤ)).map
        ((HomologicalComplex.single C₁ (.up ℤ) 0).map w))) ≫ leftDerivedSingleHom F ψ =
      leftDerivedSingleHom F (F.map w ≫ ψ) := by
  have hn := F.leftDerivedFunctorCounit.naturality ((HomotopyCategory.quotient C₁ (.up ℤ)).map
    ((HomologicalComplex.single C₁ (.up ℤ) 0).map w))
  simp only [Functor.comp_map] at hn
  rw [leftDerivedSingleHom, leftDerivedSingleHom, ← Category.assoc, hn, Category.assoc,
    ← Functor.map_comp]
  congr 2
  rw [Functor.mapHomotopyCategorySingleHom, Functor.mapHomotopyCategorySingleHom,
    Functor.mapHomotopyCategoryFactors_hom_app_eq_id,
    Functor.mapHomotopyCategoryFactors_hom_app_eq_id]
  erw [Category.id_comp, Category.id_comp, Functor.mapHomotopyCategory_map_quotient_map,
    ← Functor.map_comp]
  congr 1
  have h := (HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).hom.naturality w
  simp only [Functor.comp_map] at h
  rw [reassoc_of% h, Functor.map_comp]

/-- `leftDerivedSingleHom F φ` is an isomorphism when `φ` is. -/
instance isIso_leftDerivedSingleHom {A : C₁} {B : C₂} (φ : F.obj A ⟶ B) [IsIso φ] :
    IsIso (leftDerivedSingleHom F φ) := by
  rw [leftDerivedSingleHom, Functor.mapHomotopyCategorySingleHom]
  infer_instance

end Derived

section Factor

variable {C₁ C₂ C₃ : Type*} [Category C₁] [Category C₂] [Category C₃]
  [Abelian C₁] [Abelian C₂] [Abelian C₃]
  [HasDerivedCategory C₁] [HasDerivedCategory C₂] [HasDerivedCategory C₃]
  [MonoidalCategory C₁] [MonoidalPreadditive C₁] [HasCountableCoproducts C₁]
  [HasColimitsOfShape ℤ C₁] [HasExactColimitsOfShape ℤ C₁]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ C₁), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C₁), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C₁), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [∀ (X : C₁), PreservesColimitsOfShape ℤ ((curriedTensor C₁).obj X)]
  [∀ (X : C₁), PreservesColimitsOfShape ℤ ((curriedTensor C₁).flip.obj X)]
  [Abelian.HasFunctorialFlatResolution C₁]
  [MonoidalCategory C₂] [MonoidalPreadditive C₂] [HasCountableCoproducts C₂]
  [HasColimitsOfShape ℤ C₂] [HasExactColimitsOfShape ℤ C₂]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ C₂), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C₂), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C₂), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [∀ (X : C₂), PreservesColimitsOfShape ℤ ((curriedTensor C₂).obj X)]
  [∀ (X : C₂), PreservesColimitsOfShape ℤ ((curriedTensor C₂).flip.obj X)]
  [Abelian.HasFunctorialFlatResolution C₂]
  {F : C₁ ⥤ C₃} {G : C₁ ⥤ C₂} {H : C₂ ⥤ C₃}
  [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]

/-- The isomorphism `L(F) ≅ L(G) ⋙ L(H)` induced by `e : F ≅ G ⋙ H` is compatible with the
morphisms out of degree-zero complexes: on `A[0]`, followed by `L(H)` of the morphism induced by
`φ : G A ⟶ B` and the morphism induced by `ψ : H B ⟶ D`, it is the morphism induced by
`e_A ≫ H φ ≫ ψ`. -/
theorem leftDerivedFunctorFactorIso_hom_app_leftDerivedSingleHom (e : F ≅ G ⋙ H) {A : C₁}
    {B : C₂} {D : C₃} (φ : G.obj A ⟶ B) (ψ : H.obj B ⟶ D) :
    (Functor.leftDerivedFunctorFactorIso e).hom.app
        (Qh.obj ((HomotopyCategory.quotient C₁ (.up ℤ)).obj
          ((HomologicalComplex.single C₁ (.up ℤ) 0).obj A))) ≫
      H.leftDerivedFunctor.map (leftDerivedSingleHom G φ) ≫ leftDerivedSingleHom H ψ =
    leftDerivedSingleHom F (e.hom.app A ≫ H.map φ ≫ ψ) := by
  rw [leftDerivedSingleHom, leftDerivedSingleHom, leftDerivedSingleHom,
    ← Functor.mapHomotopyCategorySingleHom_comp, Functor.map_comp, Functor.map_comp,
    Functor.map_comp]
  simp only [Category.assoc]
  erw [reassoc_of% (Functor.leftDerivedFunctorCounit_naturality
    (A := H) (Functor.mapHomotopyCategorySingleHom G φ)),
    reassoc_of% (Functor.leftDerivedFunctorFactorIso_hom_app_comp_counit e _)]

/-- **`L(H)` on a morphism coming from degree zero.** Let `e : F ≅ G ⋙ H` and let
`u : U[0] ⟶ L(G)(A[0])` be a morphism whose composite with `L(G)(A[0]) ≅ (G A)[0]` is induced by
`w : U ⟶ G A`. Then `L(H) u`, followed by the inverse of `L(F) ≅ L(G) ⋙ L(H)` and by
`L(F)(A[0]) ≅ (F A)[0]`, is the morphism `L(H)(U[0]) ⟶ (F A)[0]` induced by `H w ≫ e⁻¹_A`. -/
theorem leftDerivedFunctorFactorIso_inv_app_single (e : F ≅ G ⋙ H) {A : C₁} {U : C₂}
    (w : U ⟶ G.obj A)
    (u : Qh.obj ((HomotopyCategory.quotient C₂ (.up ℤ)).obj
        ((HomologicalComplex.single C₂ (.up ℤ) 0).obj U)) ⟶
      G.leftDerivedFunctor.obj (Qh.obj ((HomotopyCategory.quotient C₁ (.up ℤ)).obj
        ((HomologicalComplex.single C₁ (.up ℤ) 0).obj A))))
    (hu : u ≫ leftDerivedSingleHom G (𝟙 _) = Qh.map ((HomotopyCategory.quotient C₂ (.up ℤ)).map
        ((HomologicalComplex.single C₂ (.up ℤ) 0).map w))) :
    H.leftDerivedFunctor.map u ≫ (Functor.leftDerivedFunctorFactorIso e).inv.app
        (Qh.obj ((HomotopyCategory.quotient C₁ (.up ℤ)).obj
          ((HomologicalComplex.single C₁ (.up ℤ) 0).obj A))) ≫
      leftDerivedSingleHom F (𝟙 _) =
    leftDerivedSingleHom H (H.map w ≫ e.inv.app A) := by
  have h1 : e.hom.app A ≫ H.map (𝟙 (G.obj A)) ≫ e.inv.app A = 𝟙 (F.obj A) := by
    rw [CategoryTheory.Functor.map_id]
    exact (congrArg (fun x => e.hom.app A ≫ x) (Category.id_comp (e.inv.app A))).trans
      (e.hom_inv_id_app A)
  have hb := (leftDerivedFunctorFactorIso_hom_app_leftDerivedSingleHom e (𝟙 (G.obj A))
    (e.inv.app A)).trans (congrArg (leftDerivedSingleHom F) h1)
  have hb': (Functor.leftDerivedFunctorFactorIso e).inv.app
        (Qh.obj ((HomotopyCategory.quotient C₁ (.up ℤ)).obj
          ((HomologicalComplex.single C₁ (.up ℤ) 0).obj A))) ≫ leftDerivedSingleHom F (𝟙 _) =
      H.leftDerivedFunctor.map (leftDerivedSingleHom G (𝟙 _)) ≫
        leftDerivedSingleHom H (e.inv.app A) := by
    rw [← hb, Iso.inv_hom_id_app_assoc]
  rw [hb', ← Functor.map_comp_assoc, hu, map_single_comp_leftDerivedSingleHom]

end Factor

end Langlands.CategoryTheory
