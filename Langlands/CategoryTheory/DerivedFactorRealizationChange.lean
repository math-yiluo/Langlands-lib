import Langlands.CategoryTheory.DerivedFactorRealization

/-!
# Realization of square comparisons between four categories
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CategoryTheory.Abelian

namespace Langlands.DerivedCone

section FourCategories

variable {C₁ C₂ C₃ C₄ : Type*} [Category C₁] [Category C₂] [Category C₃] [Category C₄]
  [Abelian C₁] [Abelian C₂] [Abelian C₃] [Abelian C₄]
  [HasDerivedCategory C₁] [HasDerivedCategory C₂] [HasDerivedCategory C₃] [HasDerivedCategory C₄]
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
  [MonoidalCategory C₃] [MonoidalPreadditive C₃] [HasCountableCoproducts C₃]
  [HasColimitsOfShape ℤ C₃] [HasExactColimitsOfShape ℤ C₃]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ C₃), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C₃), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C₃), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [∀ (X : C₃), PreservesColimitsOfShape ℤ ((curriedTensor C₃).obj X)]
  [∀ (X : C₃), PreservesColimitsOfShape ℤ ((curriedTensor C₃).flip.obj X)]
  [Abelian.HasFunctorialFlatResolution C₃]

/-- **Realization of a pullback-square comparison between two squares**: for exact functors
`i : C₁ ⥤ C₂`, `s : C₂ ⥤ C₄`, `t : C₁ ⥤ C₃`, `i' : C₃ ⥤ C₄`, the isomorphism
`L(i) ⋙ L(s) ≅ L(A₁) = L(A₂) ≅ L(t) ⋙ L(i')` built from `e₁ : A₁ ≅ i ⋙ s`, `A₁ = A₂` and
`e₂ : A₂ ≅ t ⋙ i'` is computed on complexes by `e₁⁻¹ ≫ eqToHom ≫ e₂`. -/
theorem fstRealization_of_factorIso₄
    {i : C₁ ⥤ C₂} {s : C₂ ⥤ C₄} {t : C₁ ⥤ C₃} {i' : C₃ ⥤ C₄} {A₁ A₂ : C₁ ⥤ C₄}
    [i.Additive] [PreservesFiniteLimits i] [PreservesFiniteColimits i]
    [s.Additive] [PreservesFiniteLimits s] [PreservesFiniteColimits s]
    [t.Additive] [PreservesFiniteLimits t] [PreservesFiniteColimits t]
    [i'.Additive] [PreservesFiniteLimits i'] [PreservesFiniteColimits i']
    [A₁.Additive] [PreservesFiniteLimits A₁] [PreservesFiniteColimits A₁]
    [A₂.Additive] [PreservesFiniteLimits A₂] [PreservesFiniteColimits A₂]
    (e₁ : A₁ ≅ i ⋙ s) (e₂ : A₂ ≅ t ⋙ i') (hA : A₁ = A₂)
    (La : i.leftDerivedFunctor ⋙ s.leftDerivedFunctor ⟶
      t.leftDerivedFunctor ⋙ i'.leftDerivedFunctor)
    (hLa : La = ((Functor.leftDerivedFunctorFactorIso e₁).symm ≪≫
      eqToIso (by subst hA; rfl) ≪≫ Functor.leftDerivedFunctorFactorIso e₂).hom)
    (a : i ⋙ s ⟶ t ⋙ i') (ha : a = e₁.inv ≫ eqToHom hA ≫ e₂.hom) :
    FstRealization a (asIso i.leftDerivedFunctorCounit) (asIso i'.leftDerivedFunctorCounit)
      (objQNatIso t t.leftDerivedFunctor (asIso t.leftDerivedFunctorCounit))
      (objQNatIso s s.leftDerivedFunctor (asIso s.leftDerivedFunctorCounit)) La := by
  intro K
  subst hLa ha
  exact squareRealization e₁ e₂ hA K

/-- **Realization of the comparison of a `j`-square between two squares**: for exact functors
`t : C₁ ⥤ C₂`, `j' : C₂ ⥤ C₄`, `j : C₁ ⥤ C₃`, `g : C₃ ⥤ C₄`, the isomorphism
`L(t) ⋙ L(j') ≅ L(A₁) = L(A₂) ≅ L(j) ⋙ L(g)` built from `e₁ : A₁ ≅ t ⋙ j'`, `A₁ = A₂` and
`e₂ : A₂ ≅ j ⋙ g` is computed on complexes by `e₁⁻¹ ≫ eqToHom ≫ e₂`. -/
theorem jRealization_of_factorIso₄
    {t : C₁ ⥤ C₂} {j' : C₂ ⥤ C₄} {j : C₁ ⥤ C₃} {g : C₃ ⥤ C₄} {A₁ A₂ : C₁ ⥤ C₄}
    [t.Additive] [PreservesFiniteLimits t] [PreservesFiniteColimits t]
    [j'.Additive] [PreservesFiniteLimits j'] [PreservesFiniteColimits j']
    [j.Additive] [PreservesFiniteLimits j] [PreservesFiniteColimits j]
    [g.Additive] [PreservesFiniteLimits g] [PreservesFiniteColimits g]
    [A₁.Additive] [PreservesFiniteLimits A₁] [PreservesFiniteColimits A₁]
    [A₂.Additive] [PreservesFiniteLimits A₂] [PreservesFiniteColimits A₂]
    (e₁ : A₁ ≅ t ⋙ j') (e₂ : A₂ ≅ j ⋙ g) (hA : A₁ = A₂)
    (Lc : t.leftDerivedFunctor ⋙ j'.leftDerivedFunctor ⟶
      j.leftDerivedFunctor ⋙ g.leftDerivedFunctor)
    (hLc : Lc = ((Functor.leftDerivedFunctorFactorIso e₁).symm ≪≫
      eqToIso (by subst hA; rfl) ≪≫ Functor.leftDerivedFunctorFactorIso e₂).hom)
    (c : t ⋙ j' ⟶ j ⋙ g) (hc : c = e₁.inv ≫ eqToHom hA ≫ e₂.hom) :
    JRealization c (asIso j.leftDerivedFunctorCounit) (asIso j'.leftDerivedFunctorCounit)
      (objQNatIso t t.leftDerivedFunctor (asIso t.leftDerivedFunctorCounit))
      (objQNatIso g g.leftDerivedFunctor (asIso g.leftDerivedFunctorCounit)) Lc := by
  intro K
  subst hLc hc
  exact squareRealization e₁ e₂ hA K

end FourCategories

end Langlands.DerivedCone
