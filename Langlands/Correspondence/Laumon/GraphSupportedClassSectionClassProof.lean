import Langlands.Correspondence.Laumon.CurveEndomorphismGraphCoincidence
import Langlands.Correspondence.Laumon.UnitCorrespondenceClass
import WeilConjectures.PoincareDuality.ProjectionFormulaMonoidal
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.UpperStarUnitCoherence

/-!
# The supported class of a graph of the unit

The supported class of a graph of the unit is obtained from the class of its support section
by an isomorphism on the product fixed before choosing the endomorphism.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

private lemma comp_map_congr {C D : Type*} [Category C] [Category D] (G : D ⥤ C)
    {A : C} {B E : D} {i₁ i₂ : A ⟶ G.obj B} {f₁ f₂ : B ⟶ E}
    (hi : i₁ = i₂) (hf : f₁ = f₂) :
    i₁ ≫ G.map f₁ = i₂ ≫ G.map f₂ :=
  congrArg₂ CategoryStruct.comp hi (congrArg G.map hf)

section Concrete

variable {ℓ : ℕ} [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)]

/-- The unit isomorphisms of the derived pullbacks are compatible with the composition
isomorphism `L(f ≫ g)^* ≅ Lg^* ⋙ Lf^*`, read along an equality `f ≫ g = h'`. -/
private lemma εIso_upperStar_comp_eq {X Y Z : Over (Spec (.of k))}
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
    [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom]
    (f : X ⟶ Y) (g : Y ⟶ Z) (h' : X ⟶ Z) (e : f ≫ g = h') :
    (Functor.Monoidal.εIso
        (boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ h')).hom ≫
      (eqToIso (congrArg (fun t => (boundedConstructibleUpperStar
          (Profinite.padicAlgClRingObj ℓ) ℓ t).obj (𝟙_ _)) e.symm) ≪≫
        (boundedConstructibleUpperStarComp (Profinite.padicAlgClRingObj ℓ) ℓ f g).app
          (𝟙_ _)).hom =
      (Functor.Monoidal.εIso
          (boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ f)).hom ≫
        (boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ f).map
          (Functor.Monoidal.εIso
            (boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ g)).hom := by
  subst e
  have h := boundedConstructibleUpperStarComp_hom_app_unit ℓ f g
  rw [Iso.trans_hom, eqToIso_refl, Iso.refl_hom, Category.id_comp, Iso.app_hom,
    ← cancel_mono ((boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ f).map
      (Functor.Monoidal.εIso
        (boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ g)).inv ≫
      (Functor.Monoidal.εIso
        (boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ f)).inv),
    Category.assoc, h]
  simp

/-- Express the class of a section using the composite transport isomorphism. -/
private lemma comp_eq_sectionClass {S Y : Over (Spec (.of k))}
    [LocallyOfFiniteType S.hom] [QuasiCompact S.hom] [IsSeparated S.hom]
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
    (p : Y ⟶ S) (σ : S ⟶ Y) (hσ : σ ≫ p = 𝟙 S) :
    (boundedConstructibleUpperShriekId ℓ S).inv.app (𝟙_ _) ≫
        (eqToIso (congrArg (fun t : S ⟶ S => (boundedConstructibleUpperShriek ℓ t).obj
            (𝟙_ _)) hσ.symm) ≪≫
          (boundedConstructibleUpperShriekComp_padicAlgCl ℓ σ p).app (𝟙_ _)).hom =
      sectionClass ℓ p σ hσ :=
  rfl

attribute [local instance] boundedConstructibleBraiding

set_option maxHeartbeats 300000 in
set_option synthInstance.maxHeartbeats 30000 in
/-- The supported class of the graph correspondence of the unit is the class of its support
section read through an isomorphism fixed for all graphs. -/
theorem graphSupportedClassSectionClass : GraphSupportedClassSectionClassStatement.{u} := by
  intro ℓ _ k _ _ _ X _ _ _
  let εM := Functor.Monoidal.εIso
    (boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ (prod.snd : X ⨯ X ⟶ X))
  let K := 𝟙_ (Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧)
  let κ := (asIso (kunnethVerdierMap ℓ K K)).symm
  let ψ := unitIhomIso _ εM _ ≪≫ κ
  refine ⟨ψ, fun h => ?_⟩
  let εA := Functor.Monoidal.εIso
    (boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ h)
  let c := Correspondence.ofGraph K h εA.inv
  refine (Correspondence.mate_comp_verdierDualityIso_hom c).trans ?_
  let εF := Functor.Monoidal.εIso
    (boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ c.support)
  let eA := eqToIso (congrArg (fun t : c.C ⟶ X =>
      (boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ t).obj K)
      c.support_snd.symm) ≪≫
    (boundedConstructibleUpperStarComp (Profinite.padicAlgClRingObj ℓ) ℓ c.support prod.snd).app K
  let eB := eqToIso (congrArg (fun t : X ⟶ X => (boundedConstructibleUpperShriek ℓ t).obj K)
      c.support_fst.symm) ≪≫
    (boundedConstructibleUpperShriekComp_padicAlgCl ℓ c.support prod.fst).app K
  let ι := (boundedConstructibleUpperShriekId ℓ X).inv.app K
  have hpf := boundedConstructibleExceptionalProjection_unit ℓ c.support (𝟙_ _)
  have hεA := εIso_upperStar_comp_eq (ℓ := ℓ) c.support (prod.snd : X ⨯ X ⟶ X)
    c.c₂ c.support_snd
  have hw := Correspondence.supportedClass_eq (ℓ := ℓ) (X := X) (K := K) c
  have heq := homEquiv_class_comp_of_unit (boundedConstructibleUpperShriekAdjunction ℓ c.support)
    (boundedConstructibleExceptionalProjection ℓ c.support) εF hpf εM εA eA eB hεA ι κ.hom
    c.supportedClass hw
  have hψ : (unitIhomIso _ εM _).hom ≫ κ.hom = ψ.hom :=
    (Iso.trans_hom _ _).symm
  have hsection := comp_eq_sectionClass (ℓ := ℓ) (S := X) (Y := X ⨯ X) prod.fst
    c.support c.support_fst
  have hcompare := comp_map_congr (A := K)
    (B := (boundedConstructibleUpperShriek ℓ (prod.fst : X ⨯ X ⟶ X)).obj K)
    (E := externalProduct ℓ K (verdierDual ℓ K))
    (boundedConstructibleUpperShriek ℓ c.support) hsection hψ
  have hfinal := heq.trans hcompare
  exact hfinal

end Concrete

end Langlands.Henniart.Laumon
