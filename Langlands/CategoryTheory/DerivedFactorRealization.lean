import Langlands.CategoryTheory.DerivedUnitConeExchange
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.UpperStarCoherence
import WeilConjectures.CategoryTheory.DerivedCategory.Adjunction

/-!
# Isomorphisms of derived functors of exact functors, on complexes
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CategoryTheory.Abelian

namespace Langlands.DerivedCone

private lemma factor_assemble {𝒞 : Type*} [Category* 𝒞] {X₀ X₁ X₂ X₃ X₄ X₅ X₆ Y₀ Y₁ Y₂ : 𝒞}
    {lf : X₀ ⟶ X₁} {m₁ : X₁ ⟶ X₂} {m₂ : X₂ ⟶ X₃} {m₃ : X₃ ⟶ X₄} {m₄ : X₄ ⟶ X₃}
    {m₅ : X₃ ⟶ X₅} {m₆ : X₅ ⟶ X₆} {la : X₀ ⟶ Y₀} {lf' : Y₀ ⟶ X₂} {ca : Y₀ ⟶ Y₁}
    {qm : Y₁ ⟶ X₅} {ιa : Y₁ ⟶ Y₂} {qe : Y₂ ⟶ X₆}
    (hn : la ≫ lf' = lf ≫ m₁) (hc : m₃ ≫ m₄ = 𝟙 _) (hW : lf' ≫ m₂ ≫ m₅ = ca ≫ qm)
    (hq : qm ≫ m₆ = ιa ≫ qe) :
    lf ≫ m₁ ≫ m₂ ≫ m₃ ≫ m₄ ≫ m₅ ≫ m₆ = la ≫ ca ≫ ιa ≫ qe := by
  rw [reassoc_of% hc, ← reassoc_of% hn, reassoc_of% hW, hq]

section FactorIso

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
  {A : C₁ ⥤ C₃} {B : C₁ ⥤ C₂} {B' : C₂ ⥤ C₃}
  [A.Additive] [PreservesFiniteLimits A] [PreservesFiniteColimits A]
  [B.Additive] [PreservesFiniteLimits B] [PreservesFiniteColimits B]
  [B'.Additive] [PreservesFiniteLimits B'] [PreservesFiniteColimits B']

/-- The isomorphism `L(A) ≅ L(B) ⋙ L(B')` induced by `e : A ≅ B ⋙ B'`, on the image of a complex,
is the image of `e`. -/
theorem leftDerivedFunctorFactorIso_hom_app_Q (e : A ≅ B ⋙ B') (K : CochainComplex C₁ ℤ) :
    (Functor.leftDerivedFunctorFactorIso e).hom.app (DerivedCategory.Q.obj K) ≫
        B'.leftDerivedFunctor.map
          (objQIso B B.leftDerivedFunctor (asIso B.leftDerivedFunctorCounit) K).hom ≫
        (objQIso B' B'.leftDerivedFunctor (asIso B'.leftDerivedFunctorCounit)
          ((B.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)).hom =
      (objQIso A A.leftDerivedFunctor (asIso A.leftDerivedFunctorCounit) K).hom ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex e.hom (ComplexShape.up ℤ)).app K) := by
  have hW := Functor.leftDerivedFunctorFactorIso_hom_app_comp_counit e
    ((HomotopyCategory.quotient C₁ (ComplexShape.up ℤ)).obj K)
  have hn := (Functor.leftDerivedFunctorFactorIso e).hom.naturality
    ((DerivedCategory.quotientCompQhIso C₁).inv.app K)
  have hc : B'.leftDerivedFunctor.map ((DerivedCategory.quotientCompQhIso C₂).hom.app
        ((B.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) ≫
      B'.leftDerivedFunctor.map ((DerivedCategory.quotientCompQhIso C₂).inv.app
        ((B.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id]
  have hq := DerivedCategory.quotientCompQhIso_hom_naturality
    ((NatTrans.mapHomologicalComplex e.hom (ComplexShape.up ℤ)).app K)
  simp only [objQIso_hom, asIso_hom, Functor.map_comp, Category.assoc]
  exact factor_assemble hn hc hW hq

end FactorIso

private lemma square_assemble' {𝒞 : Type*} [Category* 𝒞] {X₀ X₁ X₂ X₃ Y₁ Y₂ Z₀ Z₁ W V : 𝒞}
    {cH : X₀ ⟶ X₁} {cHi : X₁ ⟶ X₀} {A₁ : X₁ ⟶ W} {A₂ : W ⟶ Z₀} {E : X₀ ⟶ X₂}
    {cH' : X₂ ⟶ X₃} {Bp₁ : X₃ ⟶ Y₂} {Bp₂ : Y₂ ⟶ Z₁} {L₁ : X₀ ⟶ Y₁} {L₂ : X₂ ⟶ V}
    {u₁ : Y₁ ⟶ Z₀} {u₁' : Z₀ ⟶ Y₁} {e₀ : Y₁ ⟶ V} {u₂ : V ⟶ Z₁} (hinv : cHi ≫ cH = 𝟙 _)
    (hc₁ : cH ≫ A₁ ≫ A₂ = L₁ ≫ u₁) (hu : u₁ ≫ u₁' = 𝟙 _) (hc₂ : cH' ≫ Bp₁ ≫ Bp₂ = L₂ ≫ u₂)
    (he : E ≫ L₂ = L₁ ≫ e₀) :
    (cHi ≫ E ≫ cH') ≫ Bp₁ ≫ Bp₂ = A₁ ≫ A₂ ≫ u₁' ≫ e₀ ≫ u₂ := by
  have h₁ : cHi ≫ L₁ = A₁ ≫ A₂ ≫ u₁' := by
    rw [← Category.comp_id L₁, ← hu, ← reassoc_of% hc₁, reassoc_of% hinv]
  rw [Category.assoc, Category.assoc, hc₂, reassoc_of% he, reassoc_of% h₁]

section Square

variable {C₁ C₂ : Type*} [Category C₁] [Category C₂] [Abelian C₁] [Abelian C₂]
  [HasDerivedCategory C₁] [HasDerivedCategory C₂]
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
  {i : C₁ ⥤ C₂} {s : C₂ ⥤ C₂} {t : C₁ ⥤ C₁} {A₁ A₂ : C₁ ⥤ C₂}
  [i.Additive] [PreservesFiniteLimits i] [PreservesFiniteColimits i]
  [s.Additive] [PreservesFiniteLimits s] [PreservesFiniteColimits s]
  [t.Additive] [PreservesFiniteLimits t] [PreservesFiniteColimits t]
  [A₁.Additive] [PreservesFiniteLimits A₁] [PreservesFiniteColimits A₁]
  [A₂.Additive] [PreservesFiniteLimits A₂] [PreservesFiniteColimits A₂]
  (e₁ : A₁ ≅ i ⋙ s) (e₂ : A₂ ≅ t ⋙ i) (hA : A₁ = A₂)

omit [MonoidalCategory C₂] [MonoidalPreadditive C₂] [HasCountableCoproducts C₂] [HasColimitsOfShape ℤ C₂]
  [HasExactColimitsOfShape ℤ C₂]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ C₂), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C₂), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C₂), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [∀ (X : C₂), PreservesColimitsOfShape ℤ ((curriedTensor C₂).obj X)]
  [∀ (X : C₂), PreservesColimitsOfShape ℤ ((curriedTensor C₂).flip.obj X)]
  [Abelian.HasFunctorialFlatResolution C₂] in
/-- The transport `L(A₁) ≅ L(A₂)` along an equality of exact functors, on complexes. -/
theorem eqToHom_leftDerivedFunctor_app_Q (K : CochainComplex C₁ ℤ)
    (h : A₁.leftDerivedFunctor = A₂.leftDerivedFunctor) :
    (eqToHom h).app (DerivedCategory.Q.obj K) ≫ (objQIso A₂ A₂.leftDerivedFunctor (asIso A₂.leftDerivedFunctorCounit) K).hom =
      (objQIso A₁ A₁.leftDerivedFunctor (asIso A₁.leftDerivedFunctorCounit) K).hom ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex (eqToHom hA)
          (ComplexShape.up ℤ)).app K) := by
  subst hA
  simp

end Square

section SquareGen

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

/-- **Realization of a square comparison**: the isomorphism `L(B₁) ⋙ L(B₁') ≅ L(A₁) = L(A₂) ≅
L(B₂) ⋙ L(B₂')` built from `e₁ : A₁ ≅ B₁ ⋙ B₁'`, `A₁ = A₂` and `e₂ : A₂ ≅ B₂ ⋙ B₂'` is computed on
complexes by `e₁⁻¹ ≫ eqToHom ≫ e₂`. -/
theorem squareRealization (K : CochainComplex D₁ ℤ) :
    ((Functor.leftDerivedFunctorFactorIso e₁).symm ≪≫ eqToIso (by subst hA; rfl) ≪≫
        Functor.leftDerivedFunctorFactorIso e₂).hom.app (DerivedCategory.Q.obj K) ≫
        B₂'.leftDerivedFunctor.map
          (objQIso B₂ B₂.leftDerivedFunctor (asIso B₂.leftDerivedFunctorCounit) K).hom ≫
        (objQIso B₂' B₂'.leftDerivedFunctor (asIso B₂'.leftDerivedFunctorCounit)
          ((B₂.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)).hom =
      B₁'.leftDerivedFunctor.map
          (objQIso B₁ B₁.leftDerivedFunctor (asIso B₁.leftDerivedFunctorCounit) K).hom ≫
        (objQIso B₁' B₁'.leftDerivedFunctor (asIso B₁'.leftDerivedFunctorCounit)
          ((B₁.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)).hom ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex (e₁.inv ≫ eqToHom hA ≫ e₂.hom)
          (ComplexShape.up ℤ)).app K) := by
  have hu : DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex e₁.hom
        (ComplexShape.up ℤ)).app K) ≫
      DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex e₁.inv (ComplexShape.up ℤ)).app K) =
        𝟙 _ :=
    (DerivedCategory.Q.map_comp _ _).symm.trans ((congrArg DerivedCategory.Q.map
      (HomologicalComplex.hom_ext _ _ fun n => e₁.hom_inv_id_app (K.X n))).trans
        (DerivedCategory.Q.map_id _))
  rw [NatTrans.mapHomologicalComplex_comp, NatTrans.mapHomologicalComplex_comp,
    NatTrans.comp_app, NatTrans.comp_app, DerivedCategory.Q.map_comp, DerivedCategory.Q.map_comp]
  exact square_assemble' (Iso.inv_hom_id_app (Functor.leftDerivedFunctorFactorIso e₁) _)
    (leftDerivedFunctorFactorIso_hom_app_Q e₁ K) hu (leftDerivedFunctorFactorIso_hom_app_Q e₂ K)
    (eqToHom_leftDerivedFunctor_app_Q (C₁ := D₁) (C₂ := D₄) hA K (by subst hA; rfl))

end SquareGen

section Square₂

variable {C₁ C₂ : Type*} [Category C₁] [Category C₂] [Abelian C₁] [Abelian C₂]
  [HasDerivedCategory C₁] [HasDerivedCategory C₂]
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
  {i : C₁ ⥤ C₂} {s : C₂ ⥤ C₂} {t : C₁ ⥤ C₁} {A₁ A₂ : C₁ ⥤ C₂}
  [i.Additive] [PreservesFiniteLimits i] [PreservesFiniteColimits i]
  [s.Additive] [PreservesFiniteLimits s] [PreservesFiniteColimits s]
  [t.Additive] [PreservesFiniteLimits t] [PreservesFiniteColimits t]
  [A₁.Additive] [PreservesFiniteLimits A₁] [PreservesFiniteColimits A₁]
  [A₂.Additive] [PreservesFiniteLimits A₂] [PreservesFiniteColimits A₂]
  (e₁ : A₁ ≅ i ⋙ s) (e₂ : A₂ ≅ t ⋙ i) (hA : A₁ = A₂)

/-- **Realization of a pullback-square comparison**: the isomorphism
`L(i) ⋙ L(s) ≅ L(A₁) = L(A₂) ≅ L(t) ⋙ L(i)` built from `e₁ : A₁ ≅ i ⋙ s`, `A₁ = A₂` and
`e₂ : A₂ ≅ t ⋙ i` is computed on complexes by `e₁⁻¹ ≫ eqToHom ≫ e₂`. -/
theorem fstRealization_of_factorIso
    (La : i.leftDerivedFunctor ⋙ s.leftDerivedFunctor ⟶ t.leftDerivedFunctor ⋙ i.leftDerivedFunctor)
    (hLa : La = ((Functor.leftDerivedFunctorFactorIso e₁).symm ≪≫
      eqToIso (by subst hA; rfl) ≪≫ Functor.leftDerivedFunctorFactorIso e₂).hom)
    (a : i ⋙ s ⟶ t ⋙ i) (ha : a = e₁.inv ≫ eqToHom hA ≫ e₂.hom) :
    FstRealization a (asIso i.leftDerivedFunctorCounit) (asIso i.leftDerivedFunctorCounit)
      (objQNatIso t t.leftDerivedFunctor (asIso t.leftDerivedFunctorCounit))
      (objQNatIso s s.leftDerivedFunctor (asIso s.leftDerivedFunctorCounit)) La := by
  intro K
  subst hLa ha
  exact squareRealization e₁ e₂ hA K

end Square₂

section Square₃

variable {C₁ C₂ : Type*} [Category C₁] [Category C₂] [Abelian C₁] [Abelian C₂]
  [HasDerivedCategory C₁] [HasDerivedCategory C₂]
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
  {t : C₁ ⥤ C₁} {j : C₁ ⥤ C₂} {g : C₂ ⥤ C₂} {A₁ A₂ : C₁ ⥤ C₂}
  [t.Additive] [PreservesFiniteLimits t] [PreservesFiniteColimits t]
  [j.Additive] [PreservesFiniteLimits j] [PreservesFiniteColimits j]
  [g.Additive] [PreservesFiniteLimits g] [PreservesFiniteColimits g]
  [A₁.Additive] [PreservesFiniteLimits A₁] [PreservesFiniteColimits A₁]
  [A₂.Additive] [PreservesFiniteLimits A₂] [PreservesFiniteColimits A₂]
  (e₁ : A₁ ≅ t ⋙ j) (e₂ : A₂ ≅ j ⋙ g) (hA : A₁ = A₂)

/-- **Realization of the comparison of the `j`-square**: the isomorphism
`L(t) ⋙ L(j) ≅ L(A₁) = L(A₂) ≅ L(j) ⋙ L(g)` is computed on complexes by
`e₁⁻¹ ≫ eqToHom ≫ e₂`. -/
theorem jRealization_of_factorIso
    (Lc : t.leftDerivedFunctor ⋙ j.leftDerivedFunctor ⟶ j.leftDerivedFunctor ⋙ g.leftDerivedFunctor)
    (hLc : Lc = ((Functor.leftDerivedFunctorFactorIso e₁).symm ≪≫
      eqToIso (by subst hA; rfl) ≪≫ Functor.leftDerivedFunctorFactorIso e₂).hom)
    (c : t ⋙ j ⟶ j ⋙ g) (hc : c = e₁.inv ≫ eqToHom hA ≫ e₂.hom) :
    JRealization c (asIso j.leftDerivedFunctorCounit) (asIso j.leftDerivedFunctorCounit)
      (objQNatIso t t.leftDerivedFunctor (asIso t.leftDerivedFunctorCounit))
      (objQNatIso g g.leftDerivedFunctor (asIso g.leftDerivedFunctorCounit)) Lc := by
  intro K
  subst hLc hc
  exact squareRealization e₁ e₂ hA K

end Square₃

section DerivedAdj

variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
  [MonoidalCategory C] [MonoidalPreadditive C]
  [HasCountableCoproducts C]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ C), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [HasColimitsOfShape ℤ C] [HasExactColimitsOfShape ℤ C]
  [∀ (X : C), PreservesColimitsOfShape ℤ ((curriedTensor C).obj X)]
  [∀ (X : C), PreservesColimitsOfShape ℤ ((curriedTensor C).flip.obj X)]
  [Abelian.HasFunctorialFlatResolution C]
  [HasDerivedCategory C] [HasDerivedCategory D]
  [HasKInjectiveResolutions D]
  {f : C ⥤ D} {g : D ⥤ C} [f.Additive] [g.Additive] [Functor.PreservesKFlatQuasiIso f]
  [PreservesFiniteLimits f] [PreservesFiniteColimits f] (adj : f ⊣ g)

/-- The unit of the derived adjunction is compatible with the unit of `adj`. -/
theorem unitCompat_derivedAdjunction :
    UnitCompat adj (asIso f.leftDerivedFunctorCounit) adj.derivedAdjunction := fun X =>
  (adj.mapHomotopyCategory (ComplexShape.up ℤ)).derivedη_fac_app
    (HomotopyCategory.quasiIso C (ComplexShape.up ℤ)) f.leftDerivedFunctorCounit
    g.rightDerivedFunctorUnit X

/-- The counit of the derived adjunction is compatible with the counit of `adj`. -/
theorem counitCompat_derivedAdjunction :
    CounitCompat adj (asIso f.leftDerivedFunctorCounit) adj.derivedAdjunction := fun Y =>
  (adj.mapHomotopyCategory (ComplexShape.up ℤ)).derivedε_fac_app
    (HomotopyCategory.quasiIso D (ComplexShape.up ℤ)) f.leftDerivedFunctorCounit
    g.rightDerivedFunctorUnit Y

end DerivedAdj

end Langlands.DerivedCone
