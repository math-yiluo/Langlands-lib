import Langlands.Geometry.LambdaAdicRealizationPullback
import Langlands.Geometry.LambdaAdicLevelUnits
import WeilConjectures.TraceFormula.PointFiberFunctorIntegral

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Geometry.LambdaAdicRealization

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory
open _root_.AlgebraicGeometry.ProEtale.CondensedRing MonObj
open scoped CategoryTheory.Obj

variable {ℓ : ℕ} [Fact ℓ.Prime] {𝒪 K : Type u} [CommRing 𝒪] [Field K] [Algebra 𝒪 K]
  (P : CoefficientPresentation ℓ 𝒪 K) (k : Type u) [Field k]

/-- The ring map `𝒪_E →+* ULift 𝒪` comparing the scalars of the point sections with those of the
étale sheaves of `ULift 𝒪`-modules. -/
noncomputable def pointLevelScalars :
    Shrink.{u + 1} (PadicAlgCl.integers ℓ P.stage.1) →+* ULift.{u + 1} 𝒪 :=
  (levelRingEquiv P).toRingHom.comp
    ((ULift.ringEquiv.symm : PadicAlgCl.integers ℓ P.stage.1 ≃+* levelCoefficients P).toRingHom.comp
      (PadicAlgCl.shrinkRingEquiv ℓ P.stage.1).symm.toRingHom)

/-- Sections over the whole point of an étale sheaf of `ULift 𝒪`-modules. -/
noncomputable abbrev pointEtaleSections :
    Sheaf (point k).left.smallEtaleTopology (ModuleCat.{u + 1} (ULift.{u + 1} 𝒪)) ⥤
      ModuleCat.{u + 1} (ULift.{u + 1} 𝒪) :=
  (sheafSections _ _).obj (op (Scheme.Etale.mk (𝟙 (point k).left)))

/-- Sections over the point of an integral module object, as an abelian group: the value at the
terminal object of the underlying abelian sheaf. -/
noncomputable def pointSectionsLevelAddEquiv (M : PointModIntegral ℓ k P.stage) :
    (pointSectionsIntegral ℓ k P.stage).obj M ≃+
      (pointEtaleSections k).obj ((levelTailRight P (point k).left).obj M) :=
  (Mod.regularHomAddEquiv _).trans
    (Sheaf.unitHomEvalAddEquiv (J := Scheme.ProEt.topology (point k).left)
      (Scheme.ProEt.isTerminalMkId (point k).left) M.X)

set_option maxHeartbeats 1000000 in
/-- The scalars act compatibly on the two sides of `pointSectionsLevelAddEquiv`. -/
theorem pointSectionsLevelAddEquiv_smul (M : PointModIntegral ℓ k P.stage)
    (a : Shrink.{u + 1} (PadicAlgCl.integers ℓ P.stage.1))
    (x : (pointSectionsIntegral ℓ k P.stage).obj M) :
    pointSectionsLevelAddEquiv P k M (a • x) =
      pointLevelScalars P a • pointSectionsLevelAddEquiv P k M x := by
  let p := ProEtale.upperStarFromPoint (point k).left
  let r := (PadicAlgCl.shrinkRingEquiv ℓ P.stage.1).symm a
  let σ := MonObj.Γ.mapFunctor p (padicIntegersConstRingHom ℓ P.stage r)
  let T := Scheme.ProEt.mk (𝟙 (point k).left)
  let x' : Mod.regular (integralRing P (point k).left) ⟶ M := x
  have h₁ : pointSectionsLevelAddEquiv P k M (a • x) =
      Sheaf.unitHomEval (J := Scheme.ProEt.topology (point k).left) T
        (η[integralRing P (point k).left] ≫ (Mod.regularLift _ σ.hom ≫ x').hom) := rfl
  have h₂ : pointSectionsLevelAddEquiv P k M x =
      Sheaf.unitHomEval (J := Scheme.ProEt.topology (point k).left) T
        (η[integralRing P (point k).left] ≫ x'.hom) := rfl
  have hσ : Sheaf.constRingSheafSection (Scheme.ProEt.topology (point k).left)
      (ULift.up r : levelCoefficients P) ≫ discreteToIntegral P (point k).left = σ.hom :=
    constRingSheafSection_comp_discreteToIntegral (P := P) (point k).left (ULift.up r)
  rw [h₁]
  refine (congrArg (Sheaf.unitHomEval (J := Scheme.ProEt.topology (point k).left) T)
    (Mod.one_comp_regularLift_comp_hom σ.hom x')).trans ?_
  refine (Sheaf.unitHomEval_comp (J := Scheme.ProEt.topology (point k).left) T
    (η[integralRing P (point k).left] ≫ x'.hom) (Mod.globalSmul σ.hom M)).trans ?_
  rw [← h₂]
  have h₄ : ∀ (s : ULift.{u + 1} 𝒪)
      (y : (pointEtaleSections k).obj ((levelTailRight P (point k).left).obj M)),
      s • y = (show ((discreteModules P (point k).left).obj M).obj.obj (op T) from
        ((levelRingEquiv P).symm s • (show ((discreteModules P (point k).left).obj M).obj.obj
          (op T) from y))) := fun _ _ ↦ rfl
  have h₃ : (levelRingEquiv P).symm (pointLevelScalars P a) = ULift.up r :=
    (levelRingEquiv P).symm_apply_apply _
  rw [h₄, h₃, levelSmul_eq_globalSmul, hσ]

/-- Sections over the point of integral module objects are the sections over the point of the
étale sheaves given by the right adjoint of `levelTail`, naturally and linearly. -/
noncomputable def pointSectionsLevelIso :
    pointSectionsIntegral ℓ k P.stage ≅ levelTailRight P (point k).left ⋙ pointEtaleSections k ⋙
      ModuleCat.restrictScalars (pointLevelScalars P) :=
  NatIso.ofComponents (fun M ↦
    let e : (pointSectionsIntegral ℓ k P.stage).obj M ≃+
        (ModuleCat.restrictScalars (pointLevelScalars P)).obj
          ((pointEtaleSections k).obj ((levelTailRight P (point k).left).obj M)) :=
      pointSectionsLevelAddEquiv P k M
    (AddEquiv.toLinearEquiv e (pointSectionsLevelAddEquiv_smul P k M)).toModuleIso)
    (fun {M M'} g ↦ by
      ext x
      let x' : Mod.regular (integralRing P (point k).left) ⟶ M := x
      refine (congrArg (Sheaf.unitHomEval (J := Scheme.ProEt.topology (point k).left)
        (Scheme.ProEt.mk (𝟙 (point k).left))) (Category.assoc
          (η[integralRing P (point k).left]) x'.hom g.hom).symm).trans ?_
      exact Sheaf.unitHomEval_comp (J := Scheme.ProEt.topology (point k).left)
        (Scheme.ProEt.mk (𝟙 (point k).left)) (η[integralRing P (point k).left] ≫ x'.hom) g.hom)

/-- The global sections of an étale sheaf on the point are its sections over the point. -/
noncomputable def pointSectionsEvalIso :
    EtaleDerivedSections.sections (point k).left 𝒪 ≅
      (sheafSections (point k).left.smallEtaleTopology (ModuleCat.{u} 𝒪)).obj
        (op (Scheme.Etale.mk (𝟙 (point k).left))) :=
  EtaleDerivedSections.sectionsIso (point k).left 𝒪 ≪≫
    ((sheafSections (point k).left.smallEtaleTopology (ModuleCat.{u} 𝒪)).mapIso
      (terminalIsoIsTerminal (Scheme.Etale.isTerminalMkId (point k).left)).op).symm

/-- The comparison from the lifted sections of the finite levels over the point to the sections
over the point of their integral module objects: the sections of the unit of `levelTail`. -/
noncomputable def pointLevelSectionsMap :
    EtaleDerivedSections.sections (point k).left 𝒪 ⋙
        EtaleCoefficientUniverseLift.coefficientLift 𝒪 ⋙
          ModuleCat.restrictScalars (pointLevelScalars P) ⟶
      integralLevel P (point k).left ⋙ pointSectionsIntegral ℓ k P.stage :=
  Functor.whiskerRight (pointSectionsEvalIso k).hom
      (EtaleCoefficientUniverseLift.coefficientLift 𝒪 ⋙
        ModuleCat.restrictScalars (pointLevelScalars P)) ≫
    Functor.whiskerLeft (EtaleCoefficientUniverseLift.sheafLift 𝒪 (point k).left)
      (Functor.whiskerRight (levelTailAdjunction P (point k).left).unit
        (pointEtaleSections k ⋙ ModuleCat.restrictScalars (pointLevelScalars P))) ≫
    Functor.whiskerLeft (integralLevel P (point k).left) (pointSectionsLevelIso P k).inv

variable {P} in
/-- The unit of `levelTail ⊣ levelTailRight` is an isomorphism at the lift of a sheaf whose
level unit is an isomorphism: the other three layers are an equivalence and the fully faithful
comparison pullback `ν^*`. -/
theorem isIso_levelTailAdjunction_unit_app (X : Scheme.{u}) (N : EtaleDerivedSections.ModuleSheaf X 𝒪)
    (hN : IsIso ((levelUnit P X).app N)) :
    IsIso ((levelTailAdjunction P X).unit.app
      ((EtaleCoefficientUniverseLift.sheafLift 𝒪 X).obj N)) := by
  have := ProEtale.isIso_comparisonAdjunction_unit (ModuleCat.{u + 1} (ULift.{u + 1} 𝒪)) X
  have h₂ : ∀ F, IsIso ((sheafComposeAdjunction (Scheme.ProEt.topology X)
      (ModuleCat.restrictScalarsEquivalenceOfRingEquiv.{u + 1, u + 1, u + 1}
        (levelRingEquiv P)).toAdjunction).unit.app F) := fun F ↦ by
    have : IsIso ((sheafToPresheaf _ _).map ((sheafComposeAdjunction (Scheme.ProEt.topology X)
        (ModuleCat.restrictScalarsEquivalenceOfRingEquiv.{u + 1, u + 1, u + 1}
          (levelRingEquiv P)).toAdjunction).unit.app F)) := by
      change IsIso (Functor.whiskerLeft F.obj _)
      infer_instance
    exact isIso_of_reflects_iso _ (sheafToPresheaf _ _)
  have h₄ : IsIso ((Mod.extendRestrictAdjunction (discreteToIntegral P X)).unit.app
      ((Sheaf.modConstRingSheafEquivalence (Scheme.ProEt.topology X) (levelCoefficients P)).symm.functor.obj
        ((sheafCompose (Scheme.ProEt.topology X)
          (ModuleCat.restrictScalarsEquivalenceOfRingEquiv.{u + 1, u + 1, u + 1}
            (levelRingEquiv P)).functor).obj
            ((ProEtale.comparisonUpperStar (ModuleCat (ULift.{u + 1, u} 𝒪)) X).obj
              ((EtaleCoefficientUniverseLift.sheafLift 𝒪 X).obj N))))) := hN
  simp only [levelTailAdjunction, Adjunction.comp_unit_app, Equivalence.toAdjunction_unit]
  refine IsIso.comp_isIso' inferInstance ?_
  refine @Functor.map_isIso _ _ _ _ _ _ _ _ (IsIso.comp_isIso' (h₂ _) ?_)
  refine @Functor.map_isIso _ _ _ _ _ _ _ _ (IsIso.comp_isIso' inferInstance ?_)
  exact @Functor.map_isIso _ _ _ _ _ _ _ _ h₄

/-- The comparison from lifted sections of a level over the point to the point sections of its
integral module object is an isomorphism when the level unit is. -/
theorem isIso_pointLevelSectionsMap_app (N : EtaleDerivedSections.ModuleSheaf (point k).left 𝒪)
    (hN : IsIso ((levelUnit P (point k).left).app N)) :
    IsIso ((pointLevelSectionsMap P k).app N) := by
  have := isIso_levelTailAdjunction_unit_app (point k).left N hN
  simp only [pointLevelSectionsMap, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, Functor.comp_obj]
  infer_instance

end Langlands.Geometry.LambdaAdicRealization
