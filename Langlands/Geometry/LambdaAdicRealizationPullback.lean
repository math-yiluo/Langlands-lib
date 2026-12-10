import Langlands.Geometry.LambdaAdicComparisonInputs
import Langlands.Geometry.EtaleCoefficientUniverseLiftInverseImage

/-!
# The canonical pullback comparison of the λ-adic realization

For a morphism `f : Y ⟶ X` of schemes, `integralLevelUpperStarIso` identifies the pullback of
the integral level of an étale sheaf with the integral level of its inverse image. It is the
conjugate, along the adjunctions, of the compatibility of the right adjoints with pushforward;
the only computation there is `pushforwardScalarsAgree`, on the scalars of the two
pushforwards.

`ambientPullbackMap` is the resulting canonical comparison
`f^* (ℚ̄_ℓ ⊗ᴸ lim_n F_n) ⟶ ℚ̄_ℓ ⊗ᴸ lim_n f^* F_n` of ambient realizations, and
`realizationPullbackMap` is its restriction to lisse systems on separated finite-type schemes,
between the realization functors to bounded constructible complexes.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.ProEtale.CondensedRing MonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.Functor

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Geometry.LambdaAdicRealization

variable {ℓ : ℕ} [Fact ℓ.Prime] {𝒪 K : Type u} [CommRing 𝒪] [Field K] [Algebra 𝒪 K]
  (P : CoefficientPresentation ℓ 𝒪 K)

/-- The discrete integral coefficients `ULift 𝒪_E` of the levels, in the universe `u + 1`. -/
abbrev levelCoefficients : Type (u + 1) := ULift.{u + 1} (PadicAlgCl.integers ℓ P.stage.1)

/-- The identification of the lifted integral coefficients with the lifted coefficient ring,
used by `discreteLevel`. -/
noncomputable def levelRingEquiv : levelCoefficients P ≃+* ULift.{u + 1} 𝒪 :=
  (ULift.ringEquiv.trans P.integerEquiv.symm).trans ULift.ringEquiv.symm

/-- The part of `integralLevel` after the universe lift: the comparison pullback `ν^*`, the change
of coefficients along `levelRingEquiv`, the passage to module objects over the constant ring
sheaf, and extension of scalars to the condensed integral coefficients. -/
noncomputable def levelTail (X : Scheme.{u}) :
    Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} (ULift.{u + 1} 𝒪)) ⥤
      Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (integralRing P X) :=
  ProEtale.comparisonUpperStar (ModuleCat.{u + 1} (ULift.{u + 1} 𝒪)) X ⋙
    sheafCompose _ (ModuleCat.restrictScalars (levelRingEquiv P).toRingHom) ⋙
    (Sheaf.modConstRingSheafEquivalence _ _).inverse ⋙
    Mod.extendScalars (discreteToIntegral P X)

/-- `integralLevel` is the universe lift `sheafLift` followed by `levelTail`. -/
theorem integralLevel_eq (X : Scheme.{u}) :
    integralLevel P X = EtaleCoefficientUniverseLift.sheafLift 𝒪 X ⋙ levelTail P X :=
  rfl

/-- The right adjoint of `levelTail`. -/
noncomputable def levelTailRight (X : Scheme.{u}) :
    Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (integralRing P X) ⥤
      Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} (ULift.{u + 1} 𝒪)) :=
  Mod.comap (discreteToIntegral P X) ⋙
    (Sheaf.modConstRingSheafEquivalence _ _).functor ⋙
    sheafCompose _ (ModuleCat.restrictScalars (levelRingEquiv P).symm.toRingHom) ⋙
    ProEtale.comparisonLowerStar (ModuleCat.{u + 1} (ULift.{u + 1} 𝒪)) X

/-- The adjunction `levelTail ⊣ levelTailRight`, composed of the adjunctions of its four
layers. -/
noncomputable def levelTailAdjunction (X : Scheme.{u}) : levelTail P X ⊣ levelTailRight P X :=
  (ProEtale.comparisonAdjunction (ModuleCat.{u + 1} (ULift.{u + 1} 𝒪)) X).comp
    ((sheafComposeAdjunction (Scheme.ProEt.topology X)
      (ModuleCat.restrictScalarsEquivalenceOfRingEquiv.{u + 1, u + 1, u + 1}
        (levelRingEquiv P)).toAdjunction).comp
      ((Sheaf.modConstRingSheafEquivalence _ _).symm.toAdjunction.comp
        (Mod.extendRestrictAdjunction (discreteToIntegral P X))))

/-- Restriction to the discrete coefficients, followed by the passage to sheaves of modules. -/
noncomputable abbrev discreteModules (Z : Scheme.{u}) :
    Mod (Sheaf (Scheme.ProEt.topology Z) Ab.{u + 1}) (integralRing P Z) ⥤
      Sheaf (Scheme.ProEt.topology Z) (ModuleCat.{u + 1} (levelCoefficients P)) :=
  Mod.comap (discreteToIntegral P Z) ⋙ (Sheaf.modConstRingSheafEquivalence _ _).functor

section Pullback

variable {X Y : Scheme.{u}} (f : Y ⟶ X)

/-- Pushforward of integral module objects along `f`, followed by restriction to the discrete
coefficients and the passage to sheaves of modules. -/
noncomputable abbrev pushforwardDiscrete :
    Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1}) (integralRing P Y) ⥤
      Sheaf (Scheme.ProEt.topology X) (ModuleCat.{u + 1} (levelCoefficients P)) :=
  lowerStar (Profinite.integersRingObj.{u} ℓ P.stage) f ⋙ Mod.comap (discreteToIntegral P X) ⋙
    (Sheaf.modConstRingSheafEquivalence _ _).functor

/-- Restriction to the discrete coefficients and the passage to sheaves of modules, followed by
the pushforward of sheaves of modules along `f`. -/
noncomputable abbrev discretePushforward :
    Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1}) (integralRing P Y) ⥤
      Sheaf (Scheme.ProEt.topology X) (ModuleCat.{u + 1} (levelCoefficients P)) :=
  Mod.comap (discreteToIntegral P Y) ⋙ (Sheaf.modConstRingSheafEquivalence _ _).functor ⋙
    ProEtale.lowerStar (ModuleCat.{u + 1} (levelCoefficients P)) f

variable {P} in
/-- The action of `t` on the sections of the sheaf of modules attached to an integral module
object `N` is the action on `N` of the image of the constant global section `t`. -/
theorem levelSmul_eq_globalSmul {Z : Scheme.{u}}
    (N : Mod (Sheaf (Scheme.ProEt.topology Z) Ab.{u + 1}) (integralRing P Z))
    (U : Z.ProEtᵒᵖ) (t : levelCoefficients P) (y : ((discreteModules P Z).obj N).obj.obj U) :
    t • y = (Mod.globalSmul (Sheaf.constRingSheafSection (Scheme.ProEt.topology Z) t ≫
      discreteToIntegral P Z) N).hom.app U y := by
  refine (Sheaf.modSmul_modToPresheafMod ((Mod.comap (discreteToIntegral P Z)).obj N) U _ y).trans ?_
  rw [Mod.globalSmul_comap]
  rfl

variable {P f} in
/-- If the global sections `σX` and `σY` of the integral coefficients correspond under
`η_f : Λ_X ⟶ f_* Λ_Y`, then the action of `σX` on `f_* M` is the pushforward of the action of
`σY` on `M`. -/
theorem globalSmul_lowerStar_of_comp {σX : 𝟙_ _ ⟶ integralRing P X} {σY : 𝟙_ _ ⟶ integralRing P Y}
    (hσ : σX ≫ ProEtale.condensedPushforwardHom (Profinite.integersRingObj.{u} ℓ P.stage) f =
      Functor.LaxMonoidal.ε (ProEtale.lowerStar Ab.{u + 1} f) ≫
        (ProEtale.lowerStar Ab.{u + 1} f).map σY)
    (M : Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1}) (integralRing P Y)) :
    Mod.globalSmul σX ((lowerStar (Profinite.integersRingObj.{u} ℓ P.stage) f).obj M) =
      (ProEtale.lowerStar Ab.{u + 1} f).map (Mod.globalSmul σY M) := by
  simp only [ProEtale.CondensedRing.lowerStar, Functor.comp_obj]
  rw [Mod.globalSmul_comap, hσ, Mod.globalSmul_mapMod]

/-- The constant global section `t` of the condensed integral coefficients `𝒪̲_E`. -/
noncomputable def constSection (t : levelCoefficients P) :
    𝟙_ (Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) ⟶
      Profinite.integersRingObj.{u} ℓ P.stage :=
  letI := PadicAlgCl.normedFieldOfAlgebra ℓ P.stage.1
  (Profinite.continuousMapConstRingHom.{u} (PadicAlgCl.integers ℓ P.stage.1) t.down).hom

variable {P} in
/-- The comparison `discreteToIntegral` sends the constant global section `t` to the image of
the constant global section `t` of `𝒪̲_E` under the pullback from the point. -/
theorem constRingSheafSection_comp_discreteToIntegral (Z : Scheme.{u}) (t : levelCoefficients P) :
    Sheaf.constRingSheafSection (Scheme.ProEt.topology Z) t ≫ discreteToIntegral P Z =
      Functor.LaxMonoidal.ε (ProEtale.upperStarFromPoint Z) ≫
        (ProEtale.upperStarFromPoint Z).map (constSection P t) :=
  letI := PadicAlgCl.normedFieldOfAlgebra ℓ P.stage.1
  ProEtale.constRingSheafSection_comp_constRingSheafToCondensedRingObj Z _ t.down

variable {P} in
/-- The constant global sections `t` of the integral coefficients on `X` and on `Y` correspond
under `η_f : Λ_X ⟶ f_* Λ_Y`. -/
theorem constRingSheafSection_comp_condensedPushforwardHom (t : levelCoefficients P) :
    (Sheaf.constRingSheafSection (Scheme.ProEt.topology X) t ≫ discreteToIntegral P X) ≫
        ProEtale.condensedPushforwardHom (Profinite.integersRingObj.{u} ℓ P.stage) f =
      Functor.LaxMonoidal.ε (ProEtale.lowerStar Ab.{u + 1} f) ≫
        (ProEtale.lowerStar Ab.{u + 1} f).map
          (Sheaf.constRingSheafSection (Scheme.ProEt.topology Y) t ≫ discreteToIntegral P Y) := by
  rw [constRingSheafSection_comp_discreteToIntegral, constRingSheafSection_comp_discreteToIntegral,
    Category.assoc]
  exact ProEtale.ε_comp_map_comp_condensedPushforwardHom f _ (constSection P t)

/-- The two sheaves of modules `pushforwardDiscrete` and `discretePushforward` have the same
sections, those of `M` over the pulled-back object; this states that the actions of the discrete
coefficients on them agree as well. -/
def PushforwardScalarsAgree : Prop :=
  ∀ (M : Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1}) (integralRing P Y))
    (U : X.ProEtᵒᵖ) (t : levelCoefficients P) (x : ((pushforwardDiscrete P f).obj M).obj.obj U),
    (t • x : ((pushforwardDiscrete P f).obj M).obj.obj U) =
      (t • (show ((discretePushforward P f).obj M).obj.obj U from x) :
        ((discretePushforward P f).obj M).obj.obj U)

/-- **The scalars of the two pushforwards agree**: the action of `t` through the integral
coefficients on `X` on the sections of `f_* M` is the action of `t` on the sections of `M` over
the pulled-back object. -/
theorem pushforwardScalarsAgree : PushforwardScalarsAgree P f := by
  intro M U t x
  refine (levelSmul_eq_globalSmul
    ((lowerStar (Profinite.integersRingObj.{u} ℓ P.stage) f).obj M) U t x).trans ?_
  rw [globalSmul_lowerStar_of_comp (constRingSheafSection_comp_condensedPushforwardHom f t) M,
    ProEtale.lowerStar_map_hom_app]
  exact (levelSmul_eq_globalSmul M
    (Opposite.op ((MorphismProperty.Over.pullback @WeaklyEtale ⊤ f).obj U.unop)) t x).symm

/-- The identity of sections, as an isomorphism `pushforwardDiscrete ≅ discretePushforward`. -/
noncomputable def pushforwardDiscreteIso :
    pushforwardDiscrete P f ≅ discretePushforward P f :=
  NatIso.ofComponents
    (fun M ↦ (fullyFaithfulSheafToPresheaf _ _).preimageIso
      (NatIso.ofComponents
        (fun U ↦ LinearEquiv.toModuleIso
          { toFun := fun x ↦ x
            invFun := fun x ↦ x
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun t x ↦ pushforwardScalarsAgree P f M U t x
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl })
        (fun _ ↦ rfl)))
    (fun _ ↦ rfl)

/-- The right adjoints of the two composites `levelTail ⋙ f^*` and `f^* ⋙ levelTail` agree:
the pushforward commutes with the change to discrete coefficients (by
`pushforwardScalarsAgree`), with the change of coefficients along `levelRingEquiv`, and with
`ν_*`. -/
noncomputable def levelTailRightPushforwardIso :
    lowerStar (Profinite.integersRingObj.{u} ℓ P.stage) f ⋙ levelTailRight P X ≅
      levelTailRight P Y ⋙ Etale.lowerStar (ModuleCat.{u + 1} (ULift.{u + 1} 𝒪)) f :=
  Functor.isoWhiskerRight (pushforwardDiscreteIso P f)
      (sheafCompose _ (ModuleCat.restrictScalars (levelRingEquiv P).symm.toRingHom) ⋙
        ProEtale.comparisonLowerStar (ModuleCat.{u + 1} (ULift.{u + 1} 𝒪)) X) ≪≫
    Functor.isoWhiskerLeft
      (Mod.comap (discreteToIntegral P Y) ⋙ (Sheaf.modConstRingSheafEquivalence _ _).functor ⋙
        sheafCompose _ (ModuleCat.restrictScalars (levelRingEquiv P).symm.toRingHom))
      (ProEtale.lowerStarCompComparisonLowerStarIso f (ModuleCat.{u + 1} (ULift.{u + 1} 𝒪)))

/-- The levelwise pullback comparison after the universe lift, the conjugate of
`levelTailRightPushforwardIso`. -/
noncomputable def levelTailUpperStarIso :
    Etale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} 𝒪)) f ⋙ levelTail P Y ≅
      levelTail P X ⋙ upperStar (Profinite.integersRingObj.{u} ℓ P.stage) f :=
  (conjugateIsoEquiv
    ((levelTailAdjunction P X).comp (upperStarLowerStarAdjunction _ f))
    ((Etale.upperStarLowerStarAdjunction _ f).comp (levelTailAdjunction P Y))).symm
    (levelTailRightPushforwardIso P f)

/-- **The levelwise pullback comparison** `f^* ∘ integralLevel_X ≅ integralLevel_Y ∘ f^*`. -/
noncomputable def integralLevelUpperStarIso :
    integralLevel P X ⋙ upperStar (Profinite.integersRingObj.{u} ℓ P.stage) f ≅
      EtaleInverseImage.inverseImage f 𝒪 ⋙ integralLevel P Y :=
  letI e : (EtaleCoefficientUniverseLift.sheafLift 𝒪 X ⋙ levelTail P X) ⋙
      upperStar (Profinite.integersRingObj.{u} ℓ P.stage) f ≅
      EtaleInverseImage.inverseImage f 𝒪 ⋙
        (EtaleCoefficientUniverseLift.sheafLift 𝒪 Y ⋙ levelTail P Y) :=
    Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (levelTailUpperStarIso P f).symm ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (EtaleCoefficientUniverseLift.inverseImageLiftUpperStarIso 𝒪 f).symm
        (levelTail P Y) ≪≫
      Functor.associator _ _ _
  e

end Pullback

section Realization

-- The same small-hom localization as in `LambdaAdicRealization`.
noncomputable local instance (priority := 30000) pullbackDerived {X : Scheme.{u}}
    (R : Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) [MonObj R] [IsCommMonObj R] :
    HasDerivedCategory.{u + 1} (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) R) :=
  HasDerivedCategory.ofIsGrothendieckAbelian.{u + 1, u + 1, u + 2} _

omit [Fact ℓ.Prime] [Algebra 𝒪 K] in
/-- The canonical comparison `G (lim F) ⟶ lim (F ⋙ G)`, natural in `F`. -/
@[simps]
noncomputable def limitPostNatTrans {J C D : Type*} [Category* J] [Category* C] [Category* D]
    [HasLimitsOfShape J C] [HasLimitsOfShape J D] (G : C ⥤ D) :
    lim ⋙ G ⟶ (Functor.whiskeringRight J C D).obj G ⋙ lim where
  app F := limit.post F G
  naturality F F' α := by
    refine limit.hom_ext fun j ↦ ?_
    simp only [Functor.comp_obj, Functor.comp_map, lim_map, Category.assoc, limit.post_π,
      Functor.whiskeringRight_obj_obj, Functor.whiskeringRight_obj_map, limMap_π,
      Functor.whiskerRight_app, limit.post_π_assoc, ← G.map_comp, limMap_π]

variable {X Y : Scheme.{u}} (f : Y ⟶ X)

/-- Placing in degree zero commutes with the derived pullback of integral module objects. -/
noncomputable def singleUpperStarIso :
    DerivedCategory.singleFunctor _ 0 ⋙ L((f)^*⟦Profinite.integersRingObj.{u} ℓ P.stage⟧) ≅
      (f)^*⟦Profinite.integersRingObj.{u} ℓ P.stage⟧ ⋙ DerivedCategory.singleFunctor _ 0 :=
  Functor.isoWhiskerLeft _ (leftDerivedUpperStarIsoMapDerivedCategory _ f) ≪≫
    Functor.mapDerivedCategorySingleFunctor _ 0

/-- **The canonical pullback comparison of the ambient realization**
`f^* (ℚ̄_ℓ ⊗ᴸ lim_n F_n) ⟶ ℚ̄_ℓ ⊗ᴸ lim_n f^* F_n`: the coefficient change commutes with derived
pullback, derived pullback of a module object in degree zero is its pullback, the pullback of a
limit maps to the limit of the pullbacks, and the levelwise comparison
`integralLevelUpperStarIso`. -/
noncomputable def ambientPullbackMap :
    ambientRealization P X ⋙ L((f)^*⟦Profinite.padicAlgClRingObj ℓ⟧) ⟶
      (Functor.whiskeringRight _ _ _).obj (EtaleInverseImage.inverseImage f 𝒪) ⋙
        ambientRealization P Y :=
  Functor.whiskerLeft (integralLimit P X ⋙ DerivedCategory.singleFunctor _ 0)
      (derivedUpperStarExtendScalarsIso P.condensedMap f).inv ≫
    Functor.whiskerLeft (integralLimit P X)
      (Functor.whiskerRight (singleUpperStarIso P f).hom
        L(Mod.extendScalars (rationalizationMap P Y))) ≫
    Functor.whiskerRight
      (Functor.whiskerLeft ((Functor.whiskeringRight _ _ _).obj (integralLevel P X))
        (limitPostNatTrans (f)^*⟦Profinite.integersRingObj.{u} ℓ P.stage⟧))
      (DerivedCategory.singleFunctor _ 0 ⋙ L(Mod.extendScalars (rationalizationMap P Y))) ≫
    Functor.whiskerRight
      (Functor.whiskerRight ((Functor.whiskeringRight _ _ _).map (integralLevelUpperStarIso P f).hom)
        lim)
      (DerivedCategory.singleFunctor _ 0 ⋙ L(Mod.extendScalars (rationalizationMap P Y)))

section Geometry

open EtaleDerivedSections EtaleDerivedGlobalPullback EtaleFrobeniusCorrespondenceLefschetz
open EtaleInverseImage

variable [IsLocalRing 𝒪] {Ω : Type u} [Field Ω] [Fact (ringChar Ω).Prime] [Fact (ringChar Ω ≠ ℓ)]

variable {P} in
/-- The canonical pullback comparison `ambientPullbackMap` on lisse systems, as a natural
transformation between the realization functors to bounded constructible complexes. -/
noncomputable def realizationPullbackMap {X Y : SeparatedFiniteType Ω} (g : Y.base ⟶ X.base)
    (hX : ∀ S : LisseSystems 𝒪 X.base.left, ProEtale.boundedConstructible
      (rationalRing ℓ X.base.left) ((ambientRealization P X.base.left).obj S.obj))
    (hY : ∀ S : LisseSystems 𝒪 Y.base.left, ProEtale.boundedConstructible
      (rationalRing ℓ Y.base.left) ((ambientRealization P Y.base.left).obj S.obj))
    (hL : ∀ S : LisseSystems 𝒪 X.base.left,
      IsLisseReductionSystem (S.obj ⋙ inverseImage g.left 𝒪)) :
    realizationFunctor P X.base.left hX ⋙ ordinaryPullback ℓ g ⟶
      systemPullback g.left hL ⋙ realizationFunctor P Y.base.left hY where
  app S := ObjectProperty.homMk ((ambientPullbackMap P g.left).app S.obj)
  naturality S T a := by
    ext1
    exact (ambientPullbackMap P g.left).naturality a.hom

end Geometry

end Realization

end Langlands.Geometry.LambdaAdicRealization
