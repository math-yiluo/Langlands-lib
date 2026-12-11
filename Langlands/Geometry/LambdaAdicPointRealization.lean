import Langlands.Geometry.LambdaAdicPointScalars
import Langlands.Sheaf.PointSectionsExtendScalarsProof

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Geometry.LambdaAdicRealization

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory
open _root_.AlgebraicGeometry.ProEtale.CondensedRing

-- The same small-hom localization as in `LambdaAdicRealization`.
noncomputable local instance (priority := 30000) pointRealizationDerived {X : Scheme.{u}}
    (R : Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
    [CategoryTheory.MonObj R] [CategoryTheory.IsCommMonObj R] :
    HasDerivedCategory.{u + 1}
      (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) R) :=
  HasDerivedCategory.ofIsGrothendieckAbelian.{u + 1, u + 1, u + 2} _

variable {ℓ : ℕ} [Fact ℓ.Prime] {𝒪 K : Type u} [CommRing 𝒪] [Field K] [Algebra 𝒪 K]
  (P : CoefficientPresentation ℓ 𝒪 K)

/-- The ambient realization is the scalar extension of the integral limit placed in degree
zero, naturally in the tower. -/
noncomputable def ambientRealizationIsoSingleNat (X : Scheme.{u}) :
    ambientRealization P X ≅ integralLimit P X ⋙ Mod.extendScalars (rationalizationMap P X) ⋙
      DerivedCategory.singleFunctor _ 0 :=
  Functor.isoWhiskerLeft (integralLimit P X ⋙ DerivedCategory.singleFunctor _ 0)
      (Mod.extendScalars (rationalizationMap P X)).leftDerivedFunctorIsoMapDerivedCategory ≪≫
    Functor.isoWhiskerLeft (integralLimit P X)
      ((Mod.extendScalars (rationalizationMap P X)).mapDerivedCategorySingleFunctor 0)

variable (k : Type u) [Field k]

/-- The package's two-step extension of scalars on the point is the rationalization. -/
noncomputable def pointModExtendScalarsIso :
    pointModExtendScalars ℓ k P.stage ≅ Mod.extendScalars (rationalizationMap P (point k).left) :=
  Mod.extendScalarsCompIsoOfEq (ProEtale.coefficientMap_comp _ _ (point k).left).symm

instance : PreservesLimitsOfShape ℕᵒᵖ (stageLift P) := by
  have h₁ : PreservesLimitsOfSize.{0, 0} (ModuleCat.uliftFunctor.{u + 1, u} 𝒪) :=
    preservesLimitsOfSize_shrink.{0, u, 0, u} _
  have h₂ : PreservesLimitsOfSize.{0, 0}
      (ModuleCat.restrictScalars.{u + 1}
        (ULift.ringEquiv : EtaleCoefficientUniverseLift.LiftRing 𝒪 ≃+* 𝒪).toRingHom) :=
    (EtaleCoefficientUniverseLift.restrictScalarsLiftEquivalence 𝒪).symm.toAdjunction.rightAdjoint_preservesLimits
  have h₃ : PreservesLimitsOfSize.{0, 0}
      (ModuleCat.restrictScalars.{u + 1} (pointLevelScalars P)) :=
    (ModuleCat.extendRestrictScalarsAdj.{u + 1} (pointLevelScalars P)).rightAdjoint_preservesLimits
  have h₁' : PreservesLimitsOfShape ℕᵒᵖ (ModuleCat.uliftFunctor.{u + 1, u} 𝒪) :=
    h₁.preservesLimitsOfShape
  have h₂' : PreservesLimitsOfShape ℕᵒᵖ (ModuleCat.restrictScalars.{u + 1}
      (ULift.ringEquiv : EtaleCoefficientUniverseLift.LiftRing 𝒪 ≃+* 𝒪).toRingHom) :=
    h₂.preservesLimitsOfShape
  have h₃' : PreservesLimitsOfShape ℕᵒᵖ
      (ModuleCat.restrictScalars.{u + 1} (pointLevelScalars P)) :=
    h₃.preservesLimitsOfShape
  have h₁₂ : PreservesLimitsOfShape ℕᵒᵖ (EtaleCoefficientUniverseLift.coefficientLift 𝒪) :=
    @comp_preservesLimitsOfShape _ _ _ _ _ _ _ _ _ _ h₁' h₂'
  exact @comp_preservesLimitsOfShape _ _ _ _ _ _ _ _ _ _ h₁₂ h₃'

instance : PreservesLimitsOfShape ℕᵒᵖ (pointSectionsIntegral ℓ k P.stage) := by
  have h : PreservesLimitsOfSize.{0, 0}
      (ModuleCat.restrictScalars.{u + 1} (pointIntegersScalarsOp ℓ k P.stage)) :=
    (ModuleCat.extendRestrictScalarsAdj.{u + 1} _).rightAdjoint_preservesLimits
  have h' : PreservesLimitsOfShape ℕᵒᵖ
      (ModuleCat.restrictScalars.{u + 1} (pointIntegersScalarsOp ℓ k P.stage)) :=
    h.preservesLimitsOfShape
  unfold pointSectionsIntegral coyonedaSections
  exact @comp_preservesLimitsOfShape _ _ _ _ _ _ _ _ _ _ inferInstance h'

section Map

/-- Taking global sections levelwise. -/
noncomputable abbrev towerSections :
    (ℕᵒᵖ ⥤ EtaleDerivedSections.ModuleSheaf (point k).left 𝒪) ⥤ (ℕᵒᵖ ⥤ ModuleCat.{u} 𝒪) :=
  (Functor.whiskeringRight ℕᵒᵖ _ _).obj (EtaleDerivedSections.sections (point k).left 𝒪)

/-- Extension of scalars from the integral stage to `ℚ̄_ℓ`. -/
noncomputable abbrev stageExtend :
    ModuleCat.{u + 1} (Shrink.{u + 1} (PadicAlgCl.integers ℓ P.stage.1)) ⥤
      ModuleCat.{u + 1} (PadicAlgCl ℓ) :=
  ModuleCat.extendScalars (PadicAlgCl.integersToULift ℓ P.stage.1) ⋙
    ModuleCat.restrictScalars (uliftScalars ℓ)

/-- First half: from the extended λ-module of the sections to the extended limit of the
point sections of the integral levels. -/
noncomputable def pointRealizationMapIntegral :
    towerSections k ⋙ extendedLambdaModules P ⟶
      integralLimit P (point k).left ⋙ pointSectionsIntegral ℓ k P.stage ⋙ stageExtend P :=
  Functor.whiskerLeft (towerSections k) (limStageBaseChangeIso P).inv ≫
    Functor.whiskerLeft (towerSections k)
      (Functor.whiskerRight (preservesLimitNatIso (stageLift P)).hom (stageExtend P)) ≫
    Functor.whiskerRight
      ((Functor.whiskeringRight ℕᵒᵖ _ _).map (pointLevelSectionsMap P k)) (lim ⋙ stageExtend P) ≫
    Functor.whiskerLeft ((Functor.whiskeringRight ℕᵒᵖ _ _).obj (integralLevel P (point k).left))
      (Functor.whiskerRight (preservesLimitNatIso (pointSectionsIntegral ℓ k P.stage)).inv
        (stageExtend P))

theorem isIso_pointRealizationMapIntegral_app
    (T : ℕᵒᵖ ⥤ EtaleDerivedSections.ModuleSheaf (point k).left 𝒪)
    (hT : ∀ n, IsIso ((levelUnit P (point k).left).app (T.obj n))) :
    IsIso ((pointRealizationMapIntegral P k).app T) := by
  have : IsIso (Functor.whiskerLeft T (pointLevelSectionsMap P k)) := by
    have : ∀ n, IsIso ((Functor.whiskerLeft T (pointLevelSectionsMap P k)).app n) :=
      fun n ↦ isIso_pointLevelSectionsMap_app P k (T.obj n) (hT n)
    exact NatIso.isIso_of_isIso_app _
  have h : IsIso (((Functor.whiskeringRight ℕᵒᵖ _ _).map (pointLevelSectionsMap P k)).app T) :=
    this
  simp only [pointRealizationMapIntegral, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app]
  exact IsIso.comp_isIso' inferInstance (IsIso.comp_isIso' inferInstance
    (IsIso.comp_isIso' (Functor.map_isIso _ _) inferInstance))

variable [IsSepClosed k] [Fact (ringChar k ≠ ℓ)]

/-- Second half: from the extended point sections of the integral limit to the degree-zero
graded sections of the ambient realization. -/
noncomputable def pointRealizationMapRational :
    integralLimit P (point k).left ⋙ pointSectionsIntegral ℓ k P.stage ⋙ stageExtend P ⟶
      ambientRealization P (point k).left ⋙ gradedHom ℓ k 0 :=
  Functor.whiskerLeft (integralLimit P (point k).left)
      (Functor.whiskerRight (pointSectionsExtendScalarsComparison ℓ k P.stage)
        (ModuleCat.restrictScalars (uliftScalars ℓ))) ≫
    Functor.whiskerLeft (integralLimit P (point k).left)
      (Functor.whiskerRight (pointModExtendScalarsIso P k).hom
        (pointSections ℓ k ⋙ ModuleCat.restrictScalars (uliftScalars ℓ))) ≫
    Functor.whiskerLeft
      (integralLimit P (point k).left ⋙ Mod.extendScalars (rationalizationMap P (point k).left))
      (gradedHomZeroSingleIso ℓ k).inv ≫
    Functor.whiskerRight (ambientRealizationIsoSingleNat P (point k).left).inv (gradedHom ℓ k 0)

/-- The comparison map from the extended λ-module of the global sections of a tower on a
geometric point to the degree-zero graded sections of its ambient realization. -/
noncomputable def pointRealizationMap :
    towerSections k ⋙ extendedLambdaModules P ⟶
      ambientRealization P (point k).left ⋙ gradedHom ℓ k 0 :=
  pointRealizationMapIntegral P k ≫ pointRealizationMapRational P k

instance (M) : IsIso ((pointRealizationMapRational P k).app M) := by
  have := Langlands.Sheaf.pointSectionsExtendScalars ℓ k P.stage ((integralLimit P (point k).left).obj M)
  simp only [pointRealizationMapRational, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app]
  infer_instance

theorem isIso_pointRealizationMap_app
    (T : ℕᵒᵖ ⥤ EtaleDerivedSections.ModuleSheaf (point k).left 𝒪)
    (hT : ∀ n, IsIso ((levelUnit P (point k).left).app (T.obj n))) :
    IsIso ((pointRealizationMap P k).app T) := by
  have := isIso_pointRealizationMapIntegral_app P k T hT
  simp only [pointRealizationMap, NatTrans.comp_app]
  infer_instance

end Map

end Langlands.Geometry.LambdaAdicRealization
