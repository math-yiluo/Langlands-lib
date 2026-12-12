import Langlands.Geometry.LambdaAdicIntegralLevelCohomology
import Langlands.Cohomology.RightDerivedLinear
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.DerivedComplete.Homology
import WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.ShortExactPullback

/-!
# Scalars on the comparison at finite levels
-/

noncomputable section

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Geometry.LambdaAdicRealization

open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Abelian
open _root_.CategoryTheory.Limits _root_.CategoryTheory.MonoidalCategory Opposite
open _root_.AlgebraicGeometry.ProEtale.CondensedRing
open EtaleDerivedSections EtaleCoefficientUniverseLift
open scoped _root_.CategoryTheory.Obj

attribute [local instance 30000] cohomologyPullbackReductionDerived

private theorem rightDerivedFunctor_map_center {C D : Type*} [Category C] [Category D]
    [Abelian C] [Abelian D] [HasDerivedCategory C] [HasDerivedCategory D]
    [HasKInjectiveResolutions C] (F : C ⥤ D) [F.Additive]
    (z : CatCenter C) (w : CatCenter D) (h : ∀ M, F.map (z.app M) = w.app (F.obj M))
    (D' : DerivedCategory C) :
    F.rightDerivedFunctor.map (z.derivedCategory.app D') =
      w.derivedCategory.app (F.rightDerivedFunctor.obj D') := by
  obtain ⟨I, hI, ⟨e⟩⟩ := DerivedCategory.exists_iso_Q_obj_of_isKInjective D'
  apply CatCenter.map_app_of_iso _ _ _ e.symm
  rw [← cancel_epi (F.rightDerivedFunctorObjQIso I).inv,
    ← F.rightDerivedFunctorUnitQ_eq I, CatCenter.naturality, CatCenter.derivedCategory_app_Q_obj,
    CatCenter.derivedCategory_app_Q_obj, ← F.rightDerivedFunctorUnitQ_naturality,
    CatCenter.mapHomologicalComplex_map_app F h]

private theorem singleFunctor_map_center {C : Type*} [Category C] [Abelian C]
    [HasDerivedCategory C] (z : CatCenter C) (M : C) :
    (DerivedCategory.singleFunctor C 0).map (z.app M) =
      z.derivedCategory.app ((DerivedCategory.singleFunctor C 0).obj M) := by
  let e := DerivedCategory.singleFunctorIsoCompQ C (0 : ℤ)
  apply (cancel_mono (e.hom.app M)).1
  rw [e.hom.naturality, ← CatCenter.naturality]
  apply congrArg ((e.hom.app M) ≫ ·)
  simp only [Functor.comp_obj, Functor.comp_map, CatCenter.derivedCategory_app_Q_obj]
  apply congrArg DerivedCategory.Q.map
  apply HomologicalComplex.hom_ext
  intro i
  by_cases hi : i = 0
  · subst i
    rw [CatCenter.mapHomologicalComplex_app_f, HomologicalComplex.single_map_f_self,
      ← CatCenter.naturality, Iso.hom_inv_id_assoc]
  · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ hi).eq_of_src _ _

private theorem map_smul_of_iso {R C D : Type*} [Semiring R] [Category C] [Category D]
    [Preadditive C] [Preadditive D] [Linear R C] [Linear R D]
    {F G : C ⥤ D} (e : F ≅ G) {M N : C} (f : M ⟶ N) (a : R)
    (h : G.map (a • f) = a • G.map f) :
    F.map (a • f) = a • F.map f := by
  rw [← cancel_mono (e.hom.app N), e.hom.naturality, Linear.smul_comp, e.hom.naturality,
    h, Linear.comp_smul]

private instance sectionsLinear (𝒪 : Type u) [CommRing 𝒪] (Z : Scheme.{u}) :
    @Functor.Linear 𝒪 _ (ModuleSheaf Z 𝒪) (ModuleCat.{u} 𝒪) _ _ _ _ _ _
      (EtaleDerivedSections.sections Z 𝒪) where
  map_smul {M N} f a := by
    let e : EtaleDerivedSections.sections Z 𝒪 ≅
        (sheafSections Z.smallEtaleTopology (ModuleCat.{u} 𝒪)).obj (op (⊤_ Z.Etale)) :=
      EtaleDerivedSections.sectionsIso Z 𝒪
    exact map_smul_of_iso e f a rfl

variable {ℓ : ℕ} [Fact ℓ.Prime] {𝒪 K : Type u} [CommRing 𝒪] [Field K] [Algebra 𝒪 K]
  (P : CoefficientPresentation ℓ 𝒪 K)

private abbrev IntegralStage := Shrink.{u + 1} (PadicAlgCl.integers ℓ P.stage.1)
private abbrev IntegralModAt (Z : Scheme.{u}) :=
  Mod (Sheaf (Scheme.ProEt.topology Z) Ab.{u + 1}) (integralRing P Z)

local notation "A" => IntegralStage P
local notation "I" Z => IntegralModAt P Z
local notation "Λ₀" => Profinite.integersRingObj ℓ P.stage

private def integralScalar (Z : Scheme.{u}) (a : levelCoefficients P) : CatCenter (I Z) :=
  End.of (Mod.smulNatTrans (Sheaf.constRingSheafSection (Scheme.ProEt.topology Z) a ≫
    discreteToIntegral P Z))

private theorem lowerStar_map_integralScalar {X Y : Scheme.{u}} (f : X ⟶ Y)
    (a : levelCoefficients P) (M : I X) :
    (lowerStar Λ₀ f).map ((integralScalar P X a).app M) =
      (integralScalar P Y a).app ((lowerStar Λ₀ f).obj M) := by
  apply Mod.hom_ext
  exact (globalSmul_lowerStar_of_comp (constRingSheafSection_comp_condensedPushforwardHom f a) M).symm

private theorem tail_map_integralScalar (Z : Scheme.{u}) (a : levelCoefficients P)
    (M : Sheaf Z.smallEtaleTopology (ModuleCat.{u + 1} (LiftRing 𝒪))) :
    (levelTail P Z).map ((levelRingEquiv P a) • 𝟙 M) =
      (integralScalar P Z a).app ((levelTail P Z).obj M) := by
  let z := Linear.toCatCenter (LiftRing 𝒪) (Sheaf Z.smallEtaleTopology
    (ModuleCat.{u + 1} (LiftRing 𝒪))) (levelRingEquiv P a)
  exact (levelTailAdjunction P Z).map_catCenter_app (z := z) (z' := integralScalar P Z a)
    (fun N ↦ by
      apply Sheaf.hom_ext
      ext V x
      let W := Z.toProEt.op.obj V
      let B : ModuleCat.{u + 1} (levelCoefficients P) := ((discreteModules P Z).obj N).obj.obj W
      let y : B := x
      have h' : (levelRingEquiv P).symm (levelRingEquiv P a) = a :=
        RingEquiv.symm_apply_apply _ _
      exact (congrArg (fun t ↦ (Mod.globalSmul
        (Sheaf.constRingSheafSection (Scheme.ProEt.topology Z) t ≫
          discreteToIntegral P Z) N).hom.app W y) h'.symm).trans
        (levelSmul_eq_globalSmul N W ((levelRingEquiv P).symm (levelRingEquiv P a)) y).symm) M

private theorem integralLevel_map_integralScalar (Z : Scheme.{u}) (a : levelCoefficients P)
    (N : ModuleSheaf Z 𝒪) :
    (integralLevel P Z).map (((levelRingEquiv P a).down : 𝒪) • 𝟙 N) =
      (integralScalar P Z a).app ((integralLevel P Z).obj N) :=
  tail_map_integralScalar P Z a ((sheafLift 𝒪 Z).obj N)

variable {Ω : Type u} [Field Ω]

private theorem pointSectionsIntegral_map_integralScalar (a : A)
    (M : I (Spec (CommRingCat.of Ω))) (x : (pointSectionsIntegral ℓ Ω P.stage).obj M) :
    (pointSectionsIntegral ℓ Ω P.stage).map
      ((integralScalar P (Spec (CommRingCat.of Ω))
        (ULift.up ((PadicAlgCl.shrinkRingEquiv ℓ P.stage.1).symm a))).app M) x = a • x := by
  let t : levelCoefficients P := ULift.up ((PadicAlgCl.shrinkRingEquiv ℓ P.stage.1).symm a)
  let s := Spec (CommRingCat.of Ω)
  apply (pointSectionsLevelAddEquiv P Ω M).injective
  rw [pointSectionsLevelAddEquiv_smul]
  have h := ConcreteCategory.congr_hom ((pointSectionsLevelIso P Ω).hom.naturality
    ((integralScalar P s t).app M)) x
  change pointSectionsLevelAddEquiv P Ω M
      ((pointSectionsIntegral ℓ Ω P.stage).map ((integralScalar P s t).app M) x) =
    (Mod.globalSmul (Sheaf.constRingSheafSection (Scheme.ProEt.topology s) t ≫
      discreteToIntegral P s) M).hom.app _ (pointSectionsLevelAddEquiv P Ω M x) at h
  refine h.trans ?_
  let W := op (Scheme.ProEt.mk (𝟙 s))
  let B : ModuleCat.{u + 1} (levelCoefficients P) := ((discreteModules P s).obj M).obj.obj W
  let y : B := pointSectionsLevelAddEquiv P Ω M x
  have h' : (levelRingEquiv P).symm (pointLevelScalars P a) = t :=
    (levelRingEquiv P).symm_apply_apply _
  exact (congrArg (fun k ↦ (Mod.globalSmul
    (Sheaf.constRingSheafSection (Scheme.ProEt.topology s) k ≫ discreteToIntegral P s) M).hom.app W y)
    h'.symm).trans (levelSmul_eq_globalSmul M W ((levelRingEquiv P).symm (pointLevelScalars P a)) y).symm

set_option maxHeartbeats 600000 in
private theorem integralCohomology_map_integralScalar (Y : SeparatedFiniteType Ω) (q : ℕ)
    (a : A) (N : I Y.base.left) (x : (integralPushforwardCohomology P Y q).obj
      ((DerivedCategory.singleFunctor _ 0).obj N)) :
    ((DerivedCategory.singleFunctor _ 0 ⋙ integralPushforwardCohomology P Y q).map
      ((integralScalar P Y.base.left (ULift.up ((PadicAlgCl.shrinkRingEquiv ℓ P.stage.1).symm a))).app N)) x =
        a • x := by
  let s := Spec (CommRingCat.of Ω)
  let t : levelCoefficients P := ULift.up ((PadicAlgCl.shrinkRingEquiv ℓ P.stage.1).symm a)
  let F := lowerStar Λ₀ (toPoint Y.base).left
  let D := (DerivedCategory.singleFunctor _ 0).obj N
  let z := integralScalar P Y.base.left t
  let w := integralScalar P s t
  have hs : F.rightDerivedFunctor.map ((DerivedCategory.singleFunctor _ 0).map (z.app N)) =
      w.derivedCategory.app (F.rightDerivedFunctor.obj D) :=
    (congrArg F.rightDerivedFunctor.map (singleFunctor_map_center z N)).trans
      (rightDerivedFunctor_map_center F z w
        (lowerStar_map_integralScalar P (toPoint Y.base).left t) D)
  have ht := (congrArg (DerivedCategory.homologyFunctor _ (q : ℤ)).map hs).trans
    (CatCenter.homologyFunctor_map_derivedCategory_app w (q : ℤ) (F.rightDerivedFunctor.obj D))
  exact (congrArg (fun m ↦ (pointSectionsIntegral ℓ Ω P.stage).map m x) ht).trans
    (pointSectionsIntegral_map_integralScalar P a _ x)

set_option maxHeartbeats 600000 in
/-- The finite-level comparison is linear over the integral stage. -/
def integralLevelCohomologyLinear [IsSepClosed Ω] (Y : SeparatedFiniteType Ω) (q : ℕ)
    (N : ModuleSheaf Y.base.left 𝒪) :
    (stageLift P).obj ((cohomology Y.base.left 𝒪 q).obj N) ⟶
      (integralPushforwardCohomology P Y q).obj
        ((DerivedCategory.singleFunctor _ 0).obj ((integralLevel P Y.base.left).obj N)) :=
  ModuleCat.ofHom (R := A)
    (X := (stageLift P).obj ((cohomology Y.base.left 𝒪 q).obj N))
    (Y := (integralPushforwardCohomology P Y q).obj
      ((DerivedCategory.singleFunctor _ 0).obj ((integralLevel P Y.base.left).obj N)))
    { toFun := fun x ↦ integralLevelCohomologyAddHom P Y q N (ULift.down x)
      map_add' := fun x y ↦ map_add (integralLevelCohomologyAddHom P Y q N) x.down y.down
      map_smul' := fun a x ↦ by
        let t : levelCoefficients P := ULift.up ((PadicAlgCl.shrinkRingEquiv ℓ P.stage.1).symm a)
        let r : 𝒪 := (pointLevelScalars P a).down
        let f : N ⟶ N := r • 𝟙 N
        have he : (cohomology Y.base.left 𝒪 q).map f =
            r • 𝟙 ((cohomology Y.base.left 𝒪 q).obj N) := by
          change ((sections Y.base.left 𝒪).rightDerived q).map f = _
          simp only [f, Functor.map_smul]
          exact congrArg (r • ·) (((sections Y.base.left 𝒪).rightDerived q).map_id N)
        have h := integralLevelCohomologyAddHom_naturality P Y q f x.down
        have h' := integralLevel_map_integralScalar P Y.base.left t N
        change (integralLevel P Y.base.left).map f = _ at h'
        rw [he, h'] at h
        exact h.trans (integralCohomology_map_integralScalar P Y q a _ _) }

/-- The linear comparison for individual levels, as a natural transformation. -/
def integralLevelCohomologyMap [IsSepClosed Ω] (Y : SeparatedFiniteType Ω) (q : ℕ) :
    cohomology Y.base.left 𝒪 q ⋙ stageLift P ⟶
      integralLevel P Y.base.left ⋙ DerivedCategory.singleFunctor _ 0 ⋙
        integralPushforwardCohomology P Y q where
  app N := integralLevelCohomologyLinear P Y q N
  naturality {_ _} f := ModuleCat.hom_ext (LinearMap.ext fun x ↦
    integralLevelCohomologyAddHom_naturality P Y q f x.down)

/-- Invertibility of the level unit gives a linear isomorphism on cohomology. -/
theorem isIso_integralLevelCohomologyMap_app [IsSepClosed Ω] (Y : SeparatedFiniteType Ω)
    [CompactSpace Y.base.left] [QuasiSeparatedSpace Y.base.left] (q : ℕ)
    (N : ModuleSheaf Y.base.left 𝒪) (hN : IsIso ((levelUnit P Y.base.left).app N)) :
    IsIso ((integralLevelCohomologyMap P Y q).app N) :=
  (ConcreteCategory.isIso_iff_bijective _).mpr
    ((bijective_integralLevelCohomologyAddHom P Y q N hN).comp AddEquiv.ulift.bijective)

end Langlands.Geometry.LambdaAdicRealization
