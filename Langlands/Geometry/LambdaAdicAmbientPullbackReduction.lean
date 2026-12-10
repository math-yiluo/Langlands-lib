import Langlands.Geometry.LambdaAdicDerivedPullbackCoherence
import Langlands.Geometry.EtaleInverseImageTrivialFactors

/-! # Reduction of ambient λ-adic pullback coherence to finite levels -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.ProEtale.CondensedRing MonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.Functor

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Geometry.LambdaAdicRealization

open EtaleDerivedSections EtaleInverseImage PullbackFamily

private noncomputable local instance (priority := 30000) ambientDerived {X : Scheme.{u}}
    (R : Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) [MonObj R] [IsCommMonObj R] :
    HasDerivedCategory.{u + 1} (Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) R) :=
  HasDerivedCategory.ofIsGrothendieckAbelian.{u + 1, u + 1, u + 2} _

variable (R : Type u) [CommRing R]

/-- Étale inverse image with its adjunction identity and composition comparisons. -/
noncomputable def etalePullbackData : Data (fun X ↦ ModuleSheaf X R) where
  pull f := inverseImage f R
  idIso := inverseImageId R
  compIso f g := (inverseImageComp R g f).symm

private theorem inverseImageCongr_hom_app_transport {X Y : Scheme.{u}} {f g : X ⟶ Y}
    (e : f = g) (M : ModuleSheaf Y R) :
    (inverseImageCongr R e).hom.app M =
      eqToHom (congrArg (fun t ↦ (inverseImage t R).obj M) e) := by
  subst g
  rw [inverseImageCongr_refl]
  rfl

/-- The source identity law for the étale composition comparison. -/
theorem etalePullbackData_comp_id_left {X Y : Scheme.{u}} (g : X ⟶ Y) (M : ModuleSheaf Y R) :
    ((etalePullbackData R).compIso (𝟙 X) g).hom.app M ≫
        ((etalePullbackData R).idIso X).hom.app (((etalePullbackData R).pull g).obj M) =
      eqToHom (congrArg (fun f ↦ ((etalePullbackData R).pull f).obj M) (Category.id_comp g)) := by
  let e := inverseImageComp R g (𝟙 X)
  let i := inverseImageCongr R (Category.id_comp g)
  let j := (inverseImageId R X).hom.app ((inverseImage g R).obj M)
  change e.inv.app M ≫ j = _
  rw [← inverseImageCongr_hom_app_transport R (Category.id_comp g) M]
  change e.inv.app M ≫ j = i.hom.app M
  have h : e.hom.app M = j ≫ i.inv.app M := inverseImageComp_id_source_app R g M
  apply (cancel_mono (i.inv.app M)).mp
  rw [Category.assoc, ← h, e.inv_hom_id_app, i.hom_inv_id_app]

variable {ℓ : ℕ} [Fact ℓ.Prime] {𝒪 K : Type u} [CommRing 𝒪] [Field K] [Algebra 𝒪 K]
  (P : CoefficientPresentation ℓ 𝒪 K)

/-- The finite-level comparison as a family of pullback comparison maps. -/
noncomputable def integralLevelComparison :
    Comparison (etalePullbackData 𝒪) (condensedPullbackData (Profinite.integersRingObj ℓ P.stage))
      (integralLevel P) := fun {_ _} f ↦ (integralLevelUpperStarIso P f).hom

/-- Once composition holds at each finite level, the identity law follows from the unit laws
for étale and condensed pullback. -/
theorem integralLevelComparison_respectsIdentity
    (h : Comparison.RespectsComposition (integralLevelComparison P)) :
    Comparison.RespectsIdentity (integralLevelComparison P) :=
  Comparison.respectsIdentity_of_respectsComposition h (fun X M ↦ by
    change Mono ((integralLevelUpperStarIso P (𝟙 X)).hom.app M)
    infer_instance)
    (fun X ↦ etalePullbackData_comp_id_left 𝒪 (𝟙 X))
    (fun X ↦ condensedPullbackData_comp_id_left _ (𝟙 X))

/-- The ambient comparison obtained by pasting the finite-level, limit, degree-zero,
and coefficient-change comparisons. -/
noncomputable def ambientComparison :
    Comparison ((etalePullbackData 𝒪).diagram ℕᵒᵖ)
      (derivedCondensedPullbackData (Profinite.padicAlgClRingObj ℓ)) (ambientRealization P) :=
  Comparison.comp
    (Comparison.comp (Comparison.diagram ℕᵒᵖ (integralLevelComparison P))
      (Comparison.limitPost ℕᵒᵖ (condensedPullbackData (Profinite.integersRingObj ℓ P.stage))))
    (Comparison.comp (singleComparison (Profinite.integersRingObj ℓ P.stage))
      (derivedCoefficientComparison P.condensedMap))

/-- The pasted comparison agrees with the canonical ambient map. -/
theorem ambientComparison_eq {X Y : Scheme.{u}} (f : X ⟶ Y) :
    ambientComparison P f = ambientPullbackMap P f := by
  ext1
  funext M
  simp only [ambientComparison, ambientPullbackMap, Comparison.comp, Comparison.diagram,
    Comparison.limitPost, integralLevelComparison, singleComparison, derivedCoefficientComparison,
    NatTrans.comp_app, Functor.comp_map, Functor.comp_obj, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, limitPostNatTrans_app,
    Functor.map_comp, Category.assoc]
  rfl

/-- Identity compatibility on arbitrary schemes and towers, deduced from finite-level
composition compatibility. -/
theorem ambientPullbackMap_id_of_integralLevel
    (h : Comparison.RespectsComposition (integralLevelComparison P))
    (X : Scheme.{u}) (M : ℕᵒᵖ ⥤ ModuleSheaf X 𝒪) :
    (ambientPullbackMap P (𝟙 X)).app M ≫
        (ambientRealization P X).map (Functor.whiskerLeft M (inverseImageId 𝒪 X).hom) =
      (leftDerivedUpperStarId (Profinite.padicAlgClRingObj ℓ) X).hom.app
        ((ambientRealization P X).obj M) := by
  have hc : Comparison.RespectsIdentity (ambientComparison P) :=
    Comparison.comp_respectsIdentity
      (Comparison.comp_respectsIdentity
        (Comparison.diagram_respectsIdentity ℕᵒᵖ (integralLevelComparison_respectsIdentity P h))
        (Comparison.limitPost_respectsIdentity _ _))
      (Comparison.comp_respectsIdentity (singleComparison_respectsIdentity _)
        (derivedCoefficientComparison_respectsIdentity _))
  have hi := hc X M
  rw [ambientComparison_eq] at hi
  let ι : M ⋙ inverseImage (𝟙 X) 𝒪 ⟶ M := Functor.whiskerLeft M (inverseImageId 𝒪 X).hom
  change (ambientPullbackMap P (𝟙 X)).app M ≫ (ambientRealization P X).map
    (ι ≫ 𝟙 M) =
    (leftDerivedUpperStarId (Profinite.padicAlgClRingObj ℓ) X).hom.app
      ((ambientRealization P X).obj M) at hi
  rw [Category.comp_id ι] at hi
  exact hi

/-- Composition compatibility on arbitrary schemes and towers, deduced from finite-level
composition compatibility. -/
theorem ambientPullbackMap_comp_of_integralLevel
    (h : Comparison.RespectsComposition (integralLevelComparison P))
    {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (M : ℕᵒᵖ ⥤ ModuleSheaf Z 𝒪) :
    (ambientPullbackMap P (f ≫ g)).app M ≫
        (ambientRealization P X).map (Functor.whiskerLeft M (inverseImageComp 𝒪 g f).inv ≫
          (Functor.associator M (inverseImage g 𝒪) (inverseImage f 𝒪)).inv) =
      (leftDerivedUpperStarComp (Profinite.padicAlgClRingObj ℓ) f g).hom.app
          ((ambientRealization P Z).obj M) ≫
        L((f)^*⟦Profinite.padicAlgClRingObj ℓ⟧).map ((ambientPullbackMap P g).app M) ≫
        (ambientPullbackMap P f).app (M ⋙ inverseImage g 𝒪) := by
  have hc : Comparison.RespectsComposition (ambientComparison P) :=
    Comparison.comp_respectsComposition
      (Comparison.comp_respectsComposition (Comparison.diagram_respectsComposition ℕᵒᵖ h)
        (Comparison.limitPost_respectsComposition _ _))
      (Comparison.comp_respectsComposition (singleComparison_respectsComposition _)
        (derivedCoefficientComparison_respectsComposition _))
  have hfg := hc f g M
  rw [ambientComparison_eq, ambientComparison_eq, ambientComparison_eq] at hfg
  exact hfg

end Langlands.Geometry.LambdaAdicRealization
