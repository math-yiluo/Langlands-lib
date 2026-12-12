import Langlands.Geometry.LambdaAdicProperComparisonReduction
import Langlands.Correspondence.Laumon.CoefficientChangePushHom
import Langlands.Correspondence.Laumon.ExtendScalarsPushComparison
import Langlands.Geometry.LambdaAdicWeilPointCohomology
import Langlands.Tactic.ExactModProofsReducible
import Langlands.Tactic.ExactOpaque
import Langlands.Tactic.OpaqueElaboration
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.BaseChangeTheorems.SmoothPadicAlgCl
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.UnitTransportExtendScalars
import WeilConjectures.Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

/-!
# The rational comparison of pushforward cohomology
-/

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Geometry.LambdaAdicRealization

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open _root_.AlgebraicGeometry.ProEtale.CondensedRing
open EtaleDerivedSections EtaleDerivedGlobalPullback EtaleFrobeniusCorrespondenceLefschetz
open EtaleInverseImage EtaleTorsorTrace Langlands.Shimura.Coefficients

attribute [local instance 30000] cohomologyPullbackReductionDerived

section Generic

variable {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ] [IsCommMonObj Λ]
  [MonObj Λ'] [IsCommMonObj Λ'] (a : Λ ⟶ Λ') [IsMonHom a]

/-- The push comparison commutes with the identification `R h_* = R h'_*` along an equality
`h = h'` of morphisms of schemes. -/
theorem derivedUpperStarExtendScalarsPushHom_app_eqToHom {Y S : Scheme.{u}} {h h' : Y ⟶ S}
    (e : h = h')
    (K : DerivedCategory.{u + 1} (Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1})
      (ProEtale.condensedRingObj Λ Y))) :
    (Mod.extendScalars (ProEtale.coefficientMap a S)).leftDerivedFunctor.map
        ((eqToIso (congrArg (fun h ↦ (lowerStar Λ h).rightDerivedFunctor) e)).hom.app K) ≫
      (derivedUpperStarExtendScalarsPushHom a h').app K =
    (derivedUpperStarExtendScalarsPushHom a h).app K ≫
      (eqToIso (congrArg (fun h ↦ (lowerStar Λ' h).rightDerivedFunctor) e)).hom.app
        ((Mod.extendScalars (ProEtale.coefficientMap a Y)).leftDerivedFunctor.obj K) := by
  subst e
  simp

/-- A diagram chase in an arbitrary category, used to keep the rewriting below cheap. -/
private theorem comp_chain {𝒞 : Type*} [Category 𝒞] {o₀ o₁ o₂ o₃ o₄ o₅ o₆ o₇ o₈ : 𝒞}
    {tAll : o₀ ⟶ o₃} {tA : o₀ ⟶ o₁} {tC : o₁ ⟶ o₂} {tE : o₂ ⟶ o₃} {p₃ : o₃ ⟶ o₄}
    {p₂ : o₂ ⟶ o₅} {e' : o₅ ⟶ o₄} {p₁ : o₁ ⟶ o₆} {rp : o₆ ⟶ o₇} {c' : o₇ ⟶ o₅}
    {p₀ : o₀ ⟶ o₈} {rtA : o₈ ⟶ o₆} {rb : o₈ ⟶ o₇}
    (h1 : tAll = tA ≫ tC ≫ tE) (heq : tE ≫ p₃ = p₂ ≫ e') (hcomp : tC ≫ p₂ = p₁ ≫ rp ≫ c')
    (hnat : tA ≫ p₁ = p₀ ≫ rtA) (hinner : rtA ≫ rp = rb) :
    tAll ≫ p₃ = p₀ ≫ rb ≫ c' ≫ e' := by
  subst h1
  rw [Category.assoc, Category.assoc, heq, reassoc_of% hcomp, reassoc_of% hnat,
    reassoc_of% hinner]

private theorem map_three {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {A B C' D' : C} (x : A ⟶ B) (y : B ⟶ C') (z : C' ⟶ D') :
    F.map (x ≫ y ≫ z) = F.map x ≫ F.map y ≫ F.map z := by
  simp only [Functor.map_comp]

variable {Ω : Type u} [Field Ω]

set_option maxHeartbeats 4000000 in
/-- The push comparison along the structure morphisms intertwines the pullbacks
`derivedPushforwardPullbackOver` over `Λ` and over `Λ'`: a map `c : Lg^* K ⟶ K'` over `Λ`
corresponds to `Lg^* (T K) ≅ T (Lg^* K) ⟶ T K'` over `Λ'`, where `T` is the derived extension
of scalars along `a`. -/
theorem extendScalars_map_derivedPushforwardPullbackOver
    {X Y : SeparatedFiniteType Ω} (g : Y.base ⟶ X.base)
    {K : DerivedCategory.{u + 1} (Mod (Sheaf (Scheme.ProEt.topology X.base.left) Ab.{u + 1})
      (ProEtale.condensedRingObj Λ X.base.left))}
    {K' : DerivedCategory.{u + 1} (Mod (Sheaf (Scheme.ProEt.topology Y.base.left) Ab.{u + 1})
      (ProEtale.condensedRingObj Λ Y.base.left))}
    (c : (upperStar Λ g.left).leftDerivedFunctor.obj K ⟶ K') :
    (Mod.extendScalars (ProEtale.coefficientMap a (point Ω).left)).leftDerivedFunctor.map
        (derivedPushforwardPullbackOver Λ g c) ≫
      (derivedUpperStarExtendScalarsPushHom a (toPoint Y.base).left).app K' =
    (derivedUpperStarExtendScalarsPushHom a (toPoint X.base).left).app K ≫
      derivedPushforwardPullbackOver Λ' g
        ((derivedUpperStarExtendScalarsIso a g.left).inv.app K ≫
          (Mod.extendScalars (ProEtale.coefficientMap a Y.base.left)).leftDerivedFunctor.map c) := by
  have hinner :
      (Mod.extendScalars (ProEtale.coefficientMap a X.base.left)).leftDerivedFunctor.map
          ((derivedUpperStarLowerStarAdjunction Λ g.left).unit.app K ≫
            (lowerStar Λ g.left).rightDerivedFunctor.map c) ≫
        (derivedUpperStarExtendScalarsPushHom a g.left).app K' =
      (derivedUpperStarLowerStarAdjunction Λ' g.left).unit.app
          ((Mod.extendScalars (ProEtale.coefficientMap a X.base.left)).leftDerivedFunctor.obj K) ≫
        (lowerStar Λ' g.left).rightDerivedFunctor.map
          ((derivedUpperStarExtendScalarsIso a g.left).inv.app K ≫
            (Mod.extendScalars (ProEtale.coefficientMap a Y.base.left)).leftDerivedFunctor.map c) := by
    have hnat : (Mod.extendScalars (ProEtale.coefficientMap a X.base.left)).leftDerivedFunctor.map
          ((lowerStar Λ g.left).rightDerivedFunctor.map c) ≫
          (derivedUpperStarExtendScalarsPushHom a g.left).app K' =
        (derivedUpperStarExtendScalarsPushHom a g.left).app
            ((upperStar Λ g.left).leftDerivedFunctor.obj K) ≫
          (lowerStar Λ' g.left).rightDerivedFunctor.map
            ((Mod.extendScalars (ProEtale.coefficientMap a Y.base.left)).leftDerivedFunctor.map c) :=
      (derivedUpperStarExtendScalarsPushHom a g.left).naturality c
    have hunit : (Mod.extendScalars (ProEtale.coefficientMap a X.base.left)).leftDerivedFunctor.map
          ((derivedUpperStarLowerStarAdjunction Λ g.left).unit.app K) ≫
          (derivedUpperStarExtendScalarsPushHom a g.left).app
            ((upperStar Λ g.left).leftDerivedFunctor.obj K) =
        (derivedUpperStarLowerStarAdjunction Λ' g.left).unit.app
            ((Mod.extendScalars (ProEtale.coefficientMap a X.base.left)).leftDerivedFunctor.obj K) ≫
          (lowerStar Λ' g.left).rightDerivedFunctor.map
            ((derivedUpperStarExtendScalarsIso a g.left).inv.app K) :=
      unit_mateEquiv (derivedUpperStarLowerStarAdjunction Λ g.left)
        (derivedUpperStarLowerStarAdjunction Λ' g.left)
        (derivedUpperStarExtendScalarsIso a g.left).inv K
    rw [Functor.map_comp, Category.assoc]
    refine (congrArg (fun z ↦ (Mod.extendScalars (ProEtale.coefficientMap a X.base.left)).leftDerivedFunctor.map
          ((derivedUpperStarLowerStarAdjunction Λ g.left).unit.app K) ≫ z) hnat).trans ?_
    rw [← Category.assoc]
    refine (congrArg (· ≫ (lowerStar Λ' g.left).rightDerivedFunctor.map
      ((Mod.extendScalars (ProEtale.coefficientMap a Y.base.left)).leftDerivedFunctor.map c))
      hunit).trans ?_
    rw [Category.assoc, ← Functor.map_comp]
  have hinner' :
      (lowerStar Λ' (toPoint X.base).left).rightDerivedFunctor.map
          ((Mod.extendScalars (ProEtale.coefficientMap a X.base.left)).leftDerivedFunctor.map
            ((derivedUpperStarLowerStarAdjunction Λ g.left).unit.app K ≫
              (lowerStar Λ g.left).rightDerivedFunctor.map c)) ≫
        (lowerStar Λ' (toPoint X.base).left).rightDerivedFunctor.map
          ((derivedUpperStarExtendScalarsPushHom a g.left).app K') =
      (lowerStar Λ' (toPoint X.base).left).rightDerivedFunctor.map
          ((derivedUpperStarLowerStarAdjunction Λ' g.left).unit.app
              ((Mod.extendScalars (ProEtale.coefficientMap a X.base.left)).leftDerivedFunctor.obj K) ≫
            (lowerStar Λ' g.left).rightDerivedFunctor.map
              ((derivedUpperStarExtendScalarsIso a g.left).inv.app K ≫
                (Mod.extendScalars (ProEtale.coefficientMap a Y.base.left)).leftDerivedFunctor.map
                  c)) :=
    ((lowerStar Λ' (toPoint X.base).left).rightDerivedFunctor.map_comp _ _).symm.trans
      (congrArg (lowerStar Λ' (toPoint X.base).left).rightDerivedFunctor.map hinner)
  have hnat :
      (Mod.extendScalars (ProEtale.coefficientMap a (point Ω).left)).leftDerivedFunctor.map
          ((lowerStar Λ (toPoint X.base).left).rightDerivedFunctor.map
            ((derivedUpperStarLowerStarAdjunction Λ g.left).unit.app K ≫
              (lowerStar Λ g.left).rightDerivedFunctor.map c)) ≫
        (derivedUpperStarExtendScalarsPushHom a (toPoint X.base).left).app
          ((lowerStar Λ g.left).rightDerivedFunctor.obj K') =
      (derivedUpperStarExtendScalarsPushHom a (toPoint X.base).left).app K ≫
        (lowerStar Λ' (toPoint X.base).left).rightDerivedFunctor.map
          ((Mod.extendScalars (ProEtale.coefficientMap a X.base.left)).leftDerivedFunctor.map
            ((derivedUpperStarLowerStarAdjunction Λ g.left).unit.app K ≫
              (lowerStar Λ g.left).rightDerivedFunctor.map c)) :=
    (derivedUpperStarExtendScalarsPushHom a (toPoint X.base).left).naturality
      ((derivedUpperStarLowerStarAdjunction Λ g.left).unit.app K ≫
        (lowerStar Λ g.left).rightDerivedFunctor.map c)
  have hcomp :
      (Mod.extendScalars (ProEtale.coefficientMap a (point Ω).left)).leftDerivedFunctor.map
          ((rightDerivedLowerStarComp Λ g.left (toPoint X.base).left).hom.app K') ≫
        (derivedUpperStarExtendScalarsPushHom a (g.left ≫ (toPoint X.base).left)).app K' =
      (derivedUpperStarExtendScalarsPushHom a (toPoint X.base).left).app
          ((lowerStar Λ g.left).rightDerivedFunctor.obj K') ≫
        (lowerStar Λ' (toPoint X.base).left).rightDerivedFunctor.map
          ((derivedUpperStarExtendScalarsPushHom a g.left).app K') ≫
        (rightDerivedLowerStarComp Λ' g.left (toPoint X.base).left).hom.app
          ((Mod.extendScalars (ProEtale.coefficientMap a Y.base.left)).leftDerivedFunctor.obj K') :=
    derivedUpperStarExtendScalarsPushHom_comp_app a g.left (toPoint X.base).left K'
  have heq :
      (Mod.extendScalars (ProEtale.coefficientMap a (point Ω).left)).leftDerivedFunctor.map
          ((eqToIso (congrArg (fun h ↦ (lowerStar Λ h).rightDerivedFunctor)
            (left_comp_toPoint_left g))).hom.app K') ≫
        (derivedUpperStarExtendScalarsPushHom a (toPoint Y.base).left).app K' =
      (derivedUpperStarExtendScalarsPushHom a (g.left ≫ (toPoint X.base).left)).app K' ≫
        (eqToIso (congrArg (fun h ↦ (lowerStar Λ' h).rightDerivedFunctor)
            (left_comp_toPoint_left g))).hom.app
          ((Mod.extendScalars (ProEtale.coefficientMap a Y.base.left)).leftDerivedFunctor.obj K') :=
    derivedUpperStarExtendScalarsPushHom_app_eqToHom a (left_comp_toPoint_left g) K'
  have hmap := map_three (Mod.extendScalars (ProEtale.coefficientMap a (point Ω).left)).leftDerivedFunctor
    ((lowerStar Λ (toPoint X.base).left).rightDerivedFunctor.map
      ((derivedUpperStarLowerStarAdjunction Λ g.left).unit.app K ≫
        (lowerStar Λ g.left).rightDerivedFunctor.map c))
    ((rightDerivedLowerStarComp Λ g.left (toPoint X.base).left).hom.app K')
    ((eqToIso (congrArg (fun h ↦ (lowerStar Λ h).rightDerivedFunctor)
      (left_comp_toPoint_left g))).hom.app K')
  have h := comp_chain hmap heq hcomp hnat hinner'
  delta derivedPushforwardPullbackOver
  exact_opaque [derivedUpperStarLowerStarAdjunction, rightDerivedLowerStarComp,
    derivedUpperStarExtendScalarsIso, derivedUpperStarExtendScalarsPushHom, eqToIso] h

end Generic

private theorem isIso_of_comp_eq {C : Type*} [Category C] {A B D E F : C}
    {f : A ⟶ B} {g : B ⟶ D} {a : A ⟶ E} {b : E ⟶ F} {c : F ⟶ D}
    (h : f ≫ g = a ≫ b ≫ c) [IsIso g] [IsIso a] [IsIso b] [IsIso c] : IsIso f := by
  have : IsIso (f ≫ g) := h.symm ▸ (inferInstance : IsIso (a ≫ b ≫ c))
  exact IsIso.of_isIso_comp_right f g

set_option maxHeartbeats 800000 in
private theorem isIso_pushHom_app_of_coefficientComp
    {Λ Λ' Λ'' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}}
    [MonObj Λ] [IsCommMonObj Λ] [MonObj Λ'] [IsCommMonObj Λ'] [MonObj Λ''] [IsCommMonObj Λ'']
    (a : Λ ⟶ Λ') [IsMonHom a] (b : Λ' ⟶ Λ'') [IsMonHom b] (c : Λ ⟶ Λ'') [IsMonHom c]
    (hc : a ≫ b = c) {X Y : Scheme.{u}} (f : X ⟶ Y)
    (D : DerivedCategory.{u + 1} (Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (ProEtale.condensedRingObj Λ X)))
    [IsIso ((derivedUpperStarExtendScalarsPushHom a f).app D)]
    [IsIso ((derivedUpperStarExtendScalarsPushHom b f).app
      ((Mod.extendScalars (ProEtale.coefficientMap a X)).leftDerivedFunctor.obj D))] :
    IsIso ((derivedUpperStarExtendScalarsPushHom c f).app D) :=
  isIso_of_comp_eq
    (Langlands.Henniart.Laumon.derivedUpperStarExtendScalarsPushHom_app_coefficientChangeCompIso
      a b c f hc D)

section Coefficients

variable {ℓ : ℕ} [Fact ℓ.Prime] {𝒪 K : Type u} [CommRing 𝒪] [Field K] [Algebra 𝒪 K]
  (P : CoefficientPresentation ℓ 𝒪 K)

local notation "aStage" => ProEtale.padicIntegersRingObjToContinuousMapRingObj ℓ P.stage
local notation "bStage" => Profinite.padicSubfieldRingObjToPadicAlgCl ℓ P.stage

private theorem isGE_extendScalars_toStage {X : Scheme.{u}}
    (D : DerivedCategory.{u + 1} (Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (integralRing P X))) (n : ℤ) [D.IsGE n] :
    ((Mod.extendScalars (ProEtale.coefficientMap aStage X)).leftDerivedFunctor.obj D).IsGE n := by
  have : ∀ Z : Scheme.{u}, PreservesFiniteLimits (Mod.extendScalars (ProEtale.coefficientMap aStage Z)) :=
    fun Z ↦ ProEtale.preservesFiniteLimits_extendScalars_padicIntegersToPadicSubfield ℓ P.stage Z
  exact isGE_leftDerivedFunctor_extendScalars_obj aStage D n

private theorem isIso_secondStagePushHom {X Y : Scheme.{u}} (f : X ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f]
    (D : DerivedCategory.{u + 1} (Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (integralRing P X))) (n : ℤ) [D.IsGE n] :
    IsIso ((derivedUpperStarExtendScalarsPushHom bStage f).app
      ((Mod.extendScalars (ProEtale.coefficientMap aStage X)).leftDerivedFunctor.obj D)) := by
  have h := isGE_extendScalars_toStage P D n
  exact @isIso_derivedUpperStarExtendScalarsPushHom_app_padicSubfieldRingObjToPadicAlgCl_of_isGE
    ℓ _ P.stage X Y f _ _ _ n h

private theorem isIso_compositeStagePushHom {X Y : Scheme.{u}} (f : X ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f]
    (D : DerivedCategory.{u + 1} (Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (integralRing P X))) (n : ℤ) [D.IsGE n] :
    IsIso ((derivedUpperStarExtendScalarsPushHom (aStage ≫ bStage) f).app D) := by
  have ha := isIso_derivedUpperStarExtendScalarsPushHom_app_padicIntegers_of_isGE ℓ P.stage f D n
  have hb := isIso_secondStagePushHom P f D n
  refine @isIso_pushHom_app_of_coefficientComp _ _ _ _ _ _ _ _ _ aStage _ bStage _ (aStage ≫ bStage) _
    rfl X Y f D ?_ ?_
  · exact_mod_proofs_reducible ha
  · exact_mod_proofs_reducible hb

set_option maxHeartbeats 250000 in
/-- Rationalization commutes with derived direct image of a bounded below complex along
a quasi-compact and quasi-separated morphism. -/
theorem isIso_rationalizationPushHom_app_of_isGE {X Y : Scheme.{u}} (f : X ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f]
    (D : DerivedCategory.{u + 1} (Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (integralRing P X))) (n : ℤ) [D.IsGE n] :
    IsIso ((derivedUpperStarExtendScalarsPushHom P.condensedMap f).app D) := by
  have h := isIso_compositeStagePushHom P f D n
  exact_opaque_unfolding [CoefficientPresentation.condensedMap,
    Profinite.integersRingObjToSubfieldRingObj, Profinite.subfieldRingObjToPadicAlgClRingObj]
    [derivedUpperStarExtendScalarsPushHom] h

variable (Ω : Type u) [Field Ω] [Fact (ringChar Ω).Prime] [Fact (ringChar Ω ≠ ℓ)] [IsSepClosed Ω]

set_option maxHeartbeats 1000000 in
/-- Over a separably closed point, graded Hom after derived rationalization agrees with
rationalization of sections of cohomology. -/
noncomputable def rationalizationGradedHomIso (i : ℤ) :
    (Mod.extendScalars (rationalizationMap P (point Ω).left)).leftDerivedFunctor ⋙
        gradedHom ℓ Ω (-i) ≅
      DerivedCategory.homologyFunctor _ i ⋙ pointSectionsIntegral ℓ Ω P.stage ⋙ stageExtend P := by
  haveI : IsIso (pointSectionsExtendScalarsComparison ℓ Ω P.stage) := by
    have (M : PointModIntegral ℓ Ω P.stage) :=
      Langlands.Sheaf.pointSectionsExtendScalars ℓ Ω P.stage M
    exact NatIso.isIso_of_isIso_app _
  let F := Mod.extendScalars (rationalizationMap P (point Ω).left)
  let G := pointSections ℓ Ω ⋙ WeilCoefficients.toModuleCat ℓ
  let H := DerivedCategory.homologyFunctor (PointModIntegral ℓ Ω P.stage) i
  exact Functor.isoWhiskerLeft F.leftDerivedFunctor
      (LambdaAdicWeilSheaf.gradedHomIsoPointSections ℓ Ω i) ≪≫
    Functor.isoWhiskerRight F.leftDerivedFunctorIsoMapDerivedCategory
      (DerivedCategory.homologyFunctor _ i ⋙ G) ≪≫
    Functor.isoWhiskerRight (F.mapDerivedCategoryHomologyFunctorIso i).symm G ≪≫
    Functor.isoWhiskerLeft H (Functor.isoWhiskerRight (pointModExtendScalarsIso P Ω).symm G) ≪≫
    Functor.isoWhiskerLeft H (Functor.isoWhiskerRight
      (asIso (pointSectionsExtendScalarsComparison ℓ Ω P.stage)).symm
      (ModuleCat.restrictScalars (uliftScalars ℓ)))

set_option maxHeartbeats 1000000 in
private noncomputable def rationalizationPushHomSingleIso (X : SeparatedFiniteType Ω) :
    DerivedCategory.singleFunctor _ 0 ⋙
      (lowerStar (Profinite.integersRingObj ℓ P.stage) (toPoint X.base).left).rightDerivedFunctor ⋙
      (Mod.extendScalars (rationalizationMap P (point Ω).left)).leftDerivedFunctor ≅
    DerivedCategory.singleFunctor _ 0 ⋙
      (Mod.extendScalars (rationalizationMap P X.base.left)).leftDerivedFunctor ⋙
      (lowerStar (Profinite.padicAlgClRingObj ℓ) (toPoint X.base).left).rightDerivedFunctor := by
  have : QuasiCompact (toPoint X.base).left := by rw [toPoint_left]; infer_instance
  have : QuasiSeparated (toPoint X.base).left := by rw [toPoint_left]; infer_instance
  let τ := Functor.whiskerLeft (DerivedCategory.singleFunctor _ 0)
    (derivedUpperStarExtendScalarsPushHom P.condensedMap (toPoint X.base).left)
  haveI : IsIso τ := by
    have (N : Mod (Sheaf (Scheme.ProEt.topology X.base.left) Ab.{u + 1}) (integralRing P X.base.left)) :
        IsIso (τ.app N) :=
      isIso_rationalizationPushHom_app_of_isGE P (toPoint X.base).left
        ((DerivedCategory.singleFunctor _ 0).obj N) 0
    exact NatIso.isIso_of_isIso_app τ
  exact asIso τ

/-- In cohomology, rationalization of the integral direct image is the direct image of the
rationalized complex. -/
noncomputable def rationalPushforwardIso (X : SeparatedFiniteType Ω) (i : ℤ) :
    DerivedCategory.singleFunctor _ 0 ⋙ integralPushforwardCohomology P X i ⋙ stageExtend P ≅
      DerivedCategory.singleFunctor _ 0 ⋙
        (Mod.extendScalars (rationalizationMap P X.base.left)).leftDerivedFunctor ⋙
          pushforwardCohomology ℓ X i :=
  Functor.isoWhiskerLeft (DerivedCategory.singleFunctor _ 0 ⋙
      (lowerStar (Profinite.integersRingObj ℓ P.stage) (toPoint X.base).left).rightDerivedFunctor)
    (rationalizationGradedHomIso P Ω i).symm ≪≫
  Functor.isoWhiskerRight (rationalizationPushHomSingleIso P Ω X) (gradedHom ℓ Ω (-i))

private theorem map_commuting_square {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {A B A' B' : C} {f : A ⟶ B} {g : B ⟶ B'} {f' : A ⟶ A'} {g' : A' ⟶ B'}
    (h : f ≫ g = f' ≫ g') : F.map f ≫ F.map g = F.map f' ≫ F.map g' := by
  rw [← F.map_comp, h, F.map_comp]

private theorem paste_commuting_squares {C : Type*} [Category C] {A B D A' B' D' : C}
    {f : A ⟶ B} {g : A ⟶ A'} {h : B ⟶ B'} {f' : A' ⟶ B'}
    {p : B ⟶ D} {q : D ⟶ D'} {p' : B' ⟶ D'}
    (h₁ : f ≫ h = g ≫ f') (h₂ : p ≫ q = h ≫ p') :
    (f ≫ p) ≫ q = g ≫ (f' ≫ p') := by
  rw [Category.assoc, h₂, ← Category.assoc, h₁, Category.assoc]

omit [IsSepClosed Ω] [Fact (ringChar Ω).Prime] in
set_option maxHeartbeats 250000 in
private theorem derivedPushforwardPullback_eq_over {X Y : SeparatedFiniteType Ω}
    (g : Y.base ⟶ X.base)
    {D : DerivedCategory.{u + 1} (Mod (Sheaf (Scheme.ProEt.topology X.base.left) Ab.{u + 1})
      (rationalRing ℓ X.base.left))}
    {D' : DerivedCategory.{u + 1} (Mod (Sheaf (Scheme.ProEt.topology Y.base.left) Ab.{u + 1})
      (rationalRing ℓ Y.base.left))}
    (c : (upperStar (Profinite.padicAlgClRingObj ℓ) g.left).leftDerivedFunctor.obj D ⟶ D') :
    derivedPushforwardPullback g c =
      derivedPushforwardPullbackOver (Profinite.padicAlgClRingObj ℓ) g c := by
  delta derivedPushforwardPullback derivedPushforwardPullbackOver
  exact_opaque_unfolding [] [derivedUpperStarLowerStarAdjunction, rightDerivedLowerStarComp, eqToIso]
    rfl

set_option maxHeartbeats 500000 in
/-- The rational direct-image comparison is compatible with pullbacks of integral complexes. -/
noncomputable def rationalPushforwardComparison : RationalPushforwardComparison P Ω where
  iso := rationalPushforwardIso P Ω
  pullback g i N N' c := by
    have h₁ := (rationalizationGradedHomIso P Ω i).inv.naturality
      (derivedPushforwardPullbackOver (Profinite.integersRingObj ℓ P.stage) g c)
    have h₂ := map_commuting_square (gradedHom ℓ Ω (-i))
      (extendScalars_map_derivedPushforwardPullbackOver P.condensedMap g c)
    have h := paste_commuting_squares h₁.symm h₂.symm
    simp only [rationalPushforwardIso, rationalizationPushHomSingleIso, Iso.trans_hom,
      NatTrans.comp_app, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom, Iso.symm_hom,
      Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.comp_obj, asIso_hom,
      pushforwardPullback, derivedPushforwardPullback_eq_over]
    delta integralPushforwardPullback integralPushforwardCohomology pushforwardCohomology
      rationalPullbackMap
    exact_opaque [gradedHom, rationalizationGradedHomIso, derivedUpperStarExtendScalarsIso,
      derivedUpperStarExtendScalarsPushHom, derivedPushforwardPullbackOver] h

end Coefficients

/-- The rational comparison holds over every separably closed field of positive characteristic
different from the coefficient prime. -/
theorem rationalPushforwardComparisonStatement : RationalPushforwardComparisonStatement.{u} := by
  intro Ω _ _ ℓ _ _ _ 𝒪 K _ _ _ P
  exact ⟨rationalPushforwardComparison P Ω⟩

end Langlands.Geometry.LambdaAdicRealization
