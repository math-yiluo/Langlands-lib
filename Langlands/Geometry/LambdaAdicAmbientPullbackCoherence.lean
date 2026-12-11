import Langlands.Geometry.EtaleCoefficientUniverseLiftCoherence
import Langlands.Geometry.LambdaAdicAmbientPullbackReduction
import Langlands.Geometry.LambdaAdicLevelTailCoherence

/-! # Identity and composition of the ambient λ-adic pullback map -/

open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.ProEtale.CondensedRing MonoidalCategory
open scoped CategoryTheory.Functor CategoryTheory.TwoSquare

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Geometry.LambdaAdicRealization

open EtaleCoefficientUniverseLift EtaleDerivedSections EtaleDirectImage EtaleInverseImage
open PullbackFamily

variable (R : Type u) [CommRing R]

/-- The pullback comparison when passing from étale sheaves of small modules to lifted
coefficient modules. -/
noncomputable def sheafLiftComparison :
    Comparison (etalePullbackData R) (liftedEtalePullbackData R) (sheafLift R) :=
  fun {_ _} f ↦ liftComparisonSquare R f

private theorem directImageComp_lift_hom {X Y Z : Scheme.{u}} (f : X ⟶ Y)
    (g : Y ⟶ Z) (M : ModuleSheaf X R) :
    (sheafLift R Z).map ((directImageComp (ModuleCat.{u} R) g f).hom.app M) =
      (Etale.lowerStarComp (ModuleCat.{u + 1} (LiftRing R)) f g).hom.app
        ((sheafLift R X).obj M) := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  change (coefficientLift R).map
      (((directImageComp (ModuleCat.{u} R) g f).hom.app M).hom.app U) =
    ((Etale.lowerStarComp (ModuleCat.{u + 1} (LiftRing R)) f g).hom.app
      ((sheafLift R X).obj M)).hom.app U
  rw [directImageComp_hom_app_hom_app, Etale.lowerStarComp_hom_app_hom_app]
  rfl

set_option maxHeartbeats 800000 in
private theorem liftComparisonSquare_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (liftComparisonSquare R (f ≫ g)).whiskerLeft (inverseImageComp R g f).inv =
      ((liftComparisonSquare R g) ≫ᵥ (liftComparisonSquare R f)).whiskerRight
        (Etale.upperStarComp (ModuleCat.{u + 1} (LiftRing R)) f g).hom := by
  let A := ModuleCat.{u + 1} (LiftRing R)
  let af := inverseImageAdjunction f R
  let ag := inverseImageAdjunction g R
  let ac := inverseImageAdjunction (f ≫ g) R
  let bf := Etale.upperStarLowerStarAdjunction A f
  let bg := Etale.upperStarLowerStarAdjunction A g
  let bc := Etale.upperStarLowerStarAdjunction A (f ≫ g)
  have ha : conjugateEquiv (ag.comp af) ac (inverseImageComp R g f).inv =
      (directImageComp (ModuleCat.{u} R) g f).hom := by
    have h : conjugateIsoEquiv ac (ag.comp af) (inverseImageComp R g f) =
        (directImageComp (ModuleCat.{u} R) g f).symm :=
      Iso.ext (conjugate_inverseImageComp R g f)
    exact congrArg Iso.inv h
  have hb : conjugateEquiv (bg.comp bf) bc (Etale.upperStarComp A f g).hom =
      (Etale.lowerStarComp A f g).hom :=
    congrArg Iso.hom (Etale.conjugateIsoEquiv_upperStarComp A f g)
  have hf := mate_liftComparisonSquare R f
  have hg := mate_liftComparisonSquare R g
  have hc := mate_liftComparisonSquare R (f ≫ g)
  change mateEquiv af bf _ = _ at hf
  change mateEquiv ag bg _ = _ at hg
  change mateEquiv ac bc _ = _ at hc
  apply (mateEquiv (ag.comp af) bc).injective
  rw [conjugateEquiv_mateEquiv_vcomp (ag.comp af) ac bc,
    mateEquiv_conjugateEquiv_vcomp (ag.comp af) (bg.comp bf) bc,
    mateEquiv_hcomp ag bg af bf, ha, hb, hf, hg, hc]
  apply NatTrans.ext
  funext M
  simp only [TwoSquare.whiskerTop, TwoSquare.whiskerBottom, TwoSquare.hComp,
    NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Functor.associator_inv_app, NatTrans.id_app,
    Category.id_comp, Category.comp_id]
  exact directImageComp_lift_hom R f g M

private theorem sheafLiftComparison_respectsComposition :
    Comparison.RespectsComposition (sheafLiftComparison R) := by
  intro X Y Z f g M
  have h := congr_app (liftComparisonSquare_comp R f g) M
  simp only [TwoSquare.whiskerLeft, TwoSquare.whiskerRight, TwoSquare.vComp,
    NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Category.id_comp, Category.comp_id] at h
  exact h

private theorem pastingIso_hom_app
    {A₀ A₁ B₀ B₁ C₀ C₁ : Type*} [Category* A₀] [Category* A₁]
    [Category* B₀] [Category* B₁] [Category* C₀] [Category* C₁]
    {S : A₁ ⥤ A₀} {T : B₁ ⥤ B₀} {U : C₁ ⥤ C₀} (F : A₁ ⥤ B₁)
    {F' : A₀ ⥤ B₀} {G : B₁ ⥤ C₁} (G' : B₀ ⥤ C₀)
    (a : F ⋙ T ≅ S ⋙ F') (b : G ⋙ U ≅ T ⋙ G') (M : A₁) :
    (Functor.associator F G U ≪≫ Functor.isoWhiskerLeft F b ≪≫
      (Functor.associator F T G').symm ≪≫ Functor.isoWhiskerRight a G' ≪≫
      Functor.associator S F' G').hom.app M =
      b.hom.app (F.obj M) ≫ G'.map (a.hom.app M) := by
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Category.id_comp, Category.comp_id]

private theorem respectsComposition_of_app_heq {C : Type*} [Category* C]
    {A B : C → Type*} [∀ X, Category* (A X)] [∀ X, Category* (B X)]
    {S : Data A} {T : Data B} {F G : ∀ X, A X ⥤ B X}
    (hFG : F = G) (α : Comparison S T F) (β : Comparison S T G)
    (h : ∀ ⦃X Y : C⦄ (f : X ⟶ Y) (M : A Y), HEq ((α f).app M) ((β f).app M))
    (hβ : Comparison.RespectsComposition β) : Comparison.RespectsComposition α := by
  subst G
  have hαβ : α = β := by
    funext X Y f
    apply NatTrans.ext
    funext M
    exact (h f M).eq
  exact hαβ.symm ▸ hβ

variable {ℓ : ℕ} [Fact ℓ.Prime] {𝒪 K : Type u} [CommRing 𝒪] [Field K] [Algebra 𝒪 K]
  (P : CoefficientPresentation ℓ 𝒪 K)

private theorem integralLevelComparison_app {X Y : Scheme.{u}} (f : X ⟶ Y)
    (M : ModuleSheaf Y 𝒪) :
    (integralLevelUpperStarIso P f).hom.app M =
      (levelTailUpperStarIso P f).inv.app ((sheafLift 𝒪 Y).obj M) ≫
        (levelTail P X).map ((inverseImageLiftUpperStarIso 𝒪 f).inv.app M) :=
  pastingIso_hom_app (sheafLift 𝒪 Y) (levelTail P X)
    (inverseImageLiftUpperStarIso 𝒪 f).symm (levelTailUpperStarIso P f).symm M

/-- Compatibility of the finite-level pullback comparison with composition. -/
theorem integralLevelComparison_respectsComposition :
    Comparison.RespectsComposition (integralLevelComparison P) := by
  refine respectsComposition_of_app_heq (funext (integralLevel_eq P))
    (integralLevelComparison P) (Comparison.comp (sheafLiftComparison 𝒪) (levelTailComparison P))
    ?_ (Comparison.comp_respectsComposition (sheafLiftComparison_respectsComposition 𝒪)
      (levelTailComparison_respectsComposition P))
  intro X Y f M
  exact (integralLevelComparison_app P f M).heq

noncomputable local instance (priority := 30000) coherenceDerived {X : Scheme.{u}}
    (Λ : Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ] :
    HasDerivedCategory.{u + 1} (Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) Λ) :=
  HasDerivedCategory.ofIsGrothendieckAbelian.{u + 1, u + 1, u + 2} _

/-- Identity compatibility of the ambient comparison on arbitrary schemes and towers. -/
theorem ambientPullbackMap_id (X : Scheme.{u}) (M : ℕᵒᵖ ⥤ ModuleSheaf X 𝒪) :
    (ambientPullbackMap P (𝟙 X)).app M ≫
        (ambientRealization P X).map (Functor.whiskerLeft M (inverseImageId 𝒪 X).hom) =
      (leftDerivedUpperStarId (Profinite.padicAlgClRingObj ℓ) X).hom.app
        ((ambientRealization P X).obj M) :=
  ambientPullbackMap_id_of_integralLevel P (integralLevelComparison_respectsComposition P) X M

/-- Composition compatibility of the ambient comparison on arbitrary schemes and towers. -/
theorem ambientPullbackMap_comp {X Y Z : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (M : ℕᵒᵖ ⥤ ModuleSheaf Z 𝒪) :
    (ambientPullbackMap P (f ≫ g)).app M ≫
        (ambientRealization P X).map (Functor.whiskerLeft M (inverseImageComp 𝒪 g f).inv ≫
          (Functor.associator M (inverseImage g 𝒪) (inverseImage f 𝒪)).inv) =
      (leftDerivedUpperStarComp (Profinite.padicAlgClRingObj ℓ) f g).hom.app
          ((ambientRealization P Z).obj M) ≫
        L((f)^*⟦Profinite.padicAlgClRingObj ℓ⟧).map ((ambientPullbackMap P g).app M) ≫
        (ambientPullbackMap P f).app (M ⋙ inverseImage g 𝒪) :=
  ambientPullbackMap_comp_of_integralLevel P (integralLevelComparison_respectsComposition P) f g M

end Langlands.Geometry.LambdaAdicRealization
