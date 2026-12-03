import Langlands.MathlibBase
import WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedFunctor.SingleFlat

/-!
# Naturality of the left derived functor on flat objects in degree zero

For a flat object `P` placed in degree zero, `L(F)(P[0]) ≅ (F P)[0]`
(`CategoryTheory.Functor.leftDerivedFunctorSingleFunctorIsoOfFlat`). This isomorphism is natural
in `P`: it is compatible with the maps `L(F)(t[0])` and `(F t)[0]` induced by a morphism
`t : P ⟶ Q` of flat objects.
-/

noncomputable section

namespace Langlands.CategoryTheory

open _root_.CategoryTheory Limits MonoidalCategory

universe uC uD vC vD wC wD

variable {C : Type uC} {D : Type uD} [Category.{vC} C] [Category.{vD} D] [Abelian C] [Abelian D]
  [MonoidalCategory C] [MonoidalPreadditive C]
  [HasCountableCoproducts C]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ C), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [HasColimitsOfShape ℤ C] [HasExactColimitsOfShape ℤ C]
  [∀ (X : C), PreservesColimitsOfShape ℤ ((curriedTensor C).obj X)]
  [∀ (X : C), PreservesColimitsOfShape ℤ ((curriedTensor C).flip.obj X)]
  [Abelian.HasFunctorialFlatResolution C]
  [HasDerivedCategory.{wC} C] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive] [F.PreservesKFlatQuasiIso]

/-- The isomorphism `L(F)(P[0]) ≅ (F P)[0]` for flat `P` is natural in `P`. -/
theorem leftDerivedFunctorSingleFunctorIsoOfFlat_hom_naturality {P Q : C}
    (hP : ObjectProperty.flat P) (hQ : ObjectProperty.flat Q) (t : P ⟶ Q) :
    F.leftDerivedFunctor.map ((DerivedCategory.singleFunctor C 0).map t) ≫
        (F.leftDerivedFunctorSingleFunctorIsoOfFlat hQ).hom =
      (F.leftDerivedFunctorSingleFunctorIsoOfFlat hP).hom ≫
        (DerivedCategory.singleFunctor D 0).map (F.map t) := by
  have h₂ := (DerivedCategory.quotientCompQhIso C).inv.naturality
    ((HomologicalComplex.single C (.up ℤ) 0).map t)
  have h₃ := F.leftDerivedFunctorCounit.naturality
    ((HomotopyCategory.quotient C (.up ℤ)).map ((HomologicalComplex.single C (.up ℤ) 0).map t))
  have h₄ := (F.mapHomotopyCategoryFactors (.up ℤ)).hom.naturality
    ((HomologicalComplex.single C (.up ℤ) 0).map t)
  have h₅ := (DerivedCategory.quotientCompQhIso D).hom.naturality
    ((F.mapHomologicalComplex (.up ℤ)).map ((HomologicalComplex.single C (.up ℤ) 0).map t))
  have h₆ := (HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).hom.naturality t
  have h₁ := (DerivedCategory.singleFunctorIsoCompQ C 0).hom.naturality t
  have h₇ := (DerivedCategory.singleFunctorIsoCompQ D 0).inv.naturality (F.map t)
  simp only [Functor.comp_map] at h₁ h₂ h₃ h₄ h₅ h₆ h₇
  have h₁' := congrArg F.leftDerivedFunctor.map h₁
  have h₂' := congrArg F.leftDerivedFunctor.map h₂
  simp only [Functor.map_comp] at h₁' h₂'
  simp only [Functor.leftDerivedFunctorSingleFunctorIsoOfFlat, Iso.trans_hom, Functor.mapIso_hom,
    Iso.app_hom, Iso.symm_hom, asIso_hom, Category.assoc, Functor.map_comp]
  rw [reassoc_of% h₁']
  erw [reassoc_of% h₂']
  rw [reassoc_of% h₃, ← DerivedCategory.Qh.map_comp_assoc, h₄, Functor.map_comp, Category.assoc,
    reassoc_of% h₅, ← DerivedCategory.Q.map_comp_assoc, h₆, Functor.map_comp_assoc]
  erw [h₇]

end Langlands.CategoryTheory
