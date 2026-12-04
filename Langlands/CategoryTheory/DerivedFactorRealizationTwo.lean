import Langlands.CategoryTheory.DerivedFactorRealization

/-!
# Realizations of square comparisons between different functors

`fstRealization_of_factorIso` and `jRealization_of_factorIso` (module
`Langlands.CategoryTheory.DerivedFactorRealization`) compute a comparison of derived functors
`L(i) ⋙ L(s) ≅ L(t) ⋙ L(i)` on complexes when the two outer functors are the same functor `i`.
This module proves the same statements for squares `L(i) ⋙ L(s) ≅ L(t) ⋙ L(i')` whose outer
functors `i` and `i'` may differ, as for the pullback comparison of a commutative square of
schemes `i' ≫ t = s ≫ i` between two different closed immersions. Both follow from
`squareRealization`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CategoryTheory.Abelian

namespace Langlands.DerivedCone

section SquareTwo

variable {D₁ D₂ D₃ D₄ : Type*} [Category D₁] [Category D₂] [Category D₃] [Category D₄]
  [Abelian D₁] [Abelian D₂] [Abelian D₃] [Abelian D₄]
  [HasDerivedCategory D₁] [HasDerivedCategory D₂] [HasDerivedCategory D₃] [HasDerivedCategory D₄]
  [MonoidalCategory D₁] [MonoidalPreadditive D₁] [HasCountableCoproducts D₁]
  [HasColimitsOfShape ℤ D₁] [HasExactColimitsOfShape ℤ D₁]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ D₁), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ D₁), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ D₁), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [∀ (X : D₁), PreservesColimitsOfShape ℤ ((curriedTensor D₁).obj X)]
  [∀ (X : D₁), PreservesColimitsOfShape ℤ ((curriedTensor D₁).flip.obj X)]
  [Abelian.HasFunctorialFlatResolution D₁]
  [MonoidalCategory D₂] [MonoidalPreadditive D₂] [HasCountableCoproducts D₂]
  [HasColimitsOfShape ℤ D₂] [HasExactColimitsOfShape ℤ D₂]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ D₂), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ D₂), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ D₂), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [∀ (X : D₂), PreservesColimitsOfShape ℤ ((curriedTensor D₂).obj X)]
  [∀ (X : D₂), PreservesColimitsOfShape ℤ ((curriedTensor D₂).flip.obj X)]
  [Abelian.HasFunctorialFlatResolution D₂]
  [MonoidalCategory D₃] [MonoidalPreadditive D₃] [HasCountableCoproducts D₃]
  [HasColimitsOfShape ℤ D₃] [HasExactColimitsOfShape ℤ D₃]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ D₃), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ D₃), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ D₃), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [∀ (X : D₃), PreservesColimitsOfShape ℤ ((curriedTensor D₃).obj X)]
  [∀ (X : D₃), PreservesColimitsOfShape ℤ ((curriedTensor D₃).flip.obj X)]
  [Abelian.HasFunctorialFlatResolution D₃]
  {A₁ A₂ : D₁ ⥤ D₄} {B₁ : D₁ ⥤ D₂} {B₁' : D₂ ⥤ D₄} {B₂ : D₁ ⥤ D₃} {B₂' : D₃ ⥤ D₄}
  [A₁.Additive] [PreservesFiniteLimits A₁] [PreservesFiniteColimits A₁]
  [A₂.Additive] [PreservesFiniteLimits A₂] [PreservesFiniteColimits A₂]
  [B₁.Additive] [PreservesFiniteLimits B₁] [PreservesFiniteColimits B₁]
  [B₁'.Additive] [PreservesFiniteLimits B₁'] [PreservesFiniteColimits B₁']
  [B₂.Additive] [PreservesFiniteLimits B₂] [PreservesFiniteColimits B₂]
  [B₂'.Additive] [PreservesFiniteLimits B₂'] [PreservesFiniteColimits B₂']
  (e₁ : A₁ ≅ B₁ ⋙ B₁') (e₂ : A₂ ≅ B₂ ⋙ B₂') (hA : A₁ = A₂)

/-- **Realization of a square comparison between two functors**: the isomorphism
`L(B₁) ⋙ L(B₁') ≅ L(A₁) = L(A₂) ≅ L(B₂) ⋙ L(B₂')` built from `e₁ : A₁ ≅ B₁ ⋙ B₁'`, `A₁ = A₂` and
`e₂ : A₂ ≅ B₂ ⋙ B₂'` realizes `e₁⁻¹ ≫ eqToHom ≫ e₂` in the sense of `FstRealization`, with
first functors `B₁` and `B₂'`. -/
theorem fstRealization_of_factorIso₂
    (La : B₁.leftDerivedFunctor ⋙ B₁'.leftDerivedFunctor ⟶
      B₂.leftDerivedFunctor ⋙ B₂'.leftDerivedFunctor)
    (hLa : La = ((Functor.leftDerivedFunctorFactorIso e₁).symm ≪≫
      eqToIso (by subst hA; rfl) ≪≫ Functor.leftDerivedFunctorFactorIso e₂).hom)
    (a : B₁ ⋙ B₁' ⟶ B₂ ⋙ B₂') (ha : a = e₁.inv ≫ eqToHom hA ≫ e₂.hom) :
    FstRealization a (asIso B₁.leftDerivedFunctorCounit) (asIso B₂'.leftDerivedFunctorCounit)
      (objQNatIso B₂ B₂.leftDerivedFunctor (asIso B₂.leftDerivedFunctorCounit))
      (objQNatIso B₁' B₁'.leftDerivedFunctor (asIso B₁'.leftDerivedFunctorCounit)) La := by
  intro K
  subst hLa ha
  exact squareRealization e₁ e₂ hA K

/-- **Realization of a `j`-square comparison between two functors**: the isomorphism
`L(B₁) ⋙ L(B₁') ≅ L(B₂) ⋙ L(B₂')` built from `e₁`, `A₁ = A₂` and `e₂` realizes
`e₁⁻¹ ≫ eqToHom ≫ e₂` in the sense of `JRealization`, with `j = B₂` and `j' = B₁'`. -/
theorem jRealization_of_factorIso₂
    (Lc : B₁.leftDerivedFunctor ⋙ B₁'.leftDerivedFunctor ⟶
      B₂.leftDerivedFunctor ⋙ B₂'.leftDerivedFunctor)
    (hLc : Lc = ((Functor.leftDerivedFunctorFactorIso e₁).symm ≪≫
      eqToIso (by subst hA; rfl) ≪≫ Functor.leftDerivedFunctorFactorIso e₂).hom)
    (c : B₁ ⋙ B₁' ⟶ B₂ ⋙ B₂') (hc : c = e₁.inv ≫ eqToHom hA ≫ e₂.hom) :
    JRealization c (asIso B₂.leftDerivedFunctorCounit) (asIso B₁'.leftDerivedFunctorCounit)
      (objQNatIso B₁ B₁.leftDerivedFunctor (asIso B₁.leftDerivedFunctorCounit))
      (objQNatIso B₂' B₂'.leftDerivedFunctor (asIso B₂'.leftDerivedFunctorCounit)) Lc := by
  intro K
  subst hLc hc
  exact squareRealization e₁ e₂ hA K

end SquareTwo

end Langlands.DerivedCone
