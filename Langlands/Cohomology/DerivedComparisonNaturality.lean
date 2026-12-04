import Langlands.Cohomology.DerivedComparison

/-! # Naturality of the derived composite comparison in the section functors -/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace Langlands.Cohomology.DerivedComparison

universe uC vC uD vD uE vE uF vF

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasInjectiveResolutions D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  {F : Type uF} [Category.{vF} F] [Abelian F]
  {Φ Φ' : C ⥤ E} [Φ.Additive] [Φ'.Additive] {Ψ Ψ' : D ⥤ F} [Ψ.Additive] [Ψ'.Additive]
  (P : E ⥤ F) [P.Additive] [P.PreservesHomology]
  (T : C ⥤ D) [T.Additive] [T.PreservesHomology] [T.PreservesInjectiveObjects]
  (e : Φ ⋙ P ≅ T ⋙ Ψ) (e' : Φ' ⋙ P ≅ T ⋙ Ψ')

/-- A commutative square of coefficient-dependent section maps remains commutative
after the composite right-derived comparison. -/
@[reassoc]
theorem rightDerivedCompIso_hom_commutes
    (τ : Φ ⟶ Φ') (σ : Ψ ⟶ Ψ')
    (h : ∀ X, P.map (τ.app X) ≫ e'.hom.app X = e.hom.app X ≫ σ.app (T.obj X))
    (q : ℕ) (X : C) :
    P.map ((NatTrans.rightDerived τ q).app X) ≫ (rightDerivedCompIso Φ' P T Ψ' e' q).hom.app X =
      (rightDerivedCompIso Φ P T Ψ e q).hom.app X ≫ (NatTrans.rightDerived σ q).app (T.obj X) := by
  let c := ComplexShape.up ℕ
  let I := injectiveResolution X
  let J := mapInjectiveResolution T I
  let a := (NatTrans.mapHomologicalComplex τ c).app I.cocomplex
  let b := (NatTrans.mapHomologicalComplex σ c).app J.cocomplex
  let H := HomologicalComplex.homologyFunctor F c q
  have hcomplex : (P.mapHomologicalComplex c).map a ≫ (complexIso Φ' P T Ψ' e' I.cocomplex).hom =
      (complexIso Φ P T Ψ e I.cocomplex).hom ≫ b := by
    ext i
    exact h (I.cocomplex.X i)
  change P.map ((NatTrans.rightDerived τ q).app X) ≫
      (compIsoOfResolution Φ' P T Ψ' e' I q).hom =
    (compIsoOfResolution Φ P T Ψ e I q).hom ≫ (NatTrans.rightDerived σ q).app (T.obj X)
  rw [InjectiveResolution.rightDerived_app_eq τ I q, InjectiveResolution.rightDerived_app_eq σ J q]
  simp only [compIsoOfResolution, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    Functor.map_comp, Category.assoc]
  rw [← P.map_comp_assoc (I.isoRightDerivedObj Φ' q).inv (I.isoRightDerivedObj Φ' q).hom,
    Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id_assoc]
  rw [mapHomologyIso_inv_naturality_assoc P a q, ← H.map_comp_assoc, hcomplex, H.map_comp, Category.assoc]

end Langlands.Cohomology.DerivedComparison
