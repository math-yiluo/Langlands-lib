import Langlands.Geometry.LambdaAdicIntegralLevelCohomology
import Langlands.Geometry.EtaleProEtaleInverseImageCohomology
import Langlands.Geometry.EtaleCoefficientUniverseLiftCoherence
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.UpperLowerStar.WeaklyEtaleBaseChange

/-!
# Pullback of the map from a discrete level to its integral realization
-/

noncomputable section

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Geometry.LambdaAdicRealization

open _root_.AlgebraicGeometry _root_.CategoryTheory
open _root_.AlgebraicGeometry.ProEtale.CondensedRing
open EtaleDerivedSections EtaleInverseImage EtaleCoefficientUniverseLift
open EtaleConstantUnitPullback EtaleProEtaleCohomologyComparison
open scoped _root_.CategoryTheory.Obj _root_.CategoryTheory.TwoSquare

section Mates

variable {A A' B B' C C' D D' : Type*}
  [Category A] [Category A'] [Category B] [Category B']
  [Category C] [Category C'] [Category D] [Category D']
  {L : A ⥤ B} {R : B ⥤ A} {L' : A' ⥤ B'} {R' : B' ⥤ A'}
  {N : C ⥤ D} {S : D ⥤ C} {N' : C' ⥤ D'} {S' : D' ⥤ C'}
  {Fa : A ⥤ A'} {Ga : A' ⥤ A} {Fb : B ⥤ B'} {Gb : B' ⥤ B}
  {Fc : C ⥤ C'} {Gc : C' ⥤ C} {Fd : D ⥤ D'} {Gd : D' ⥤ D}
  {U : A ⥤ C} {U' : A' ⥤ C'} {V : B ⥤ D} {V' : B' ⥤ D'}
  (l : L ⊣ R) (l' : L' ⊣ R') (n : N ⊣ S) (n' : N' ⊣ S')
  (a : Fa ⊣ Ga) (b : Fb ⊣ Gb) (c : Fc ⊣ Gc) (d : Fd ⊣ Gd)

private theorem inverse_image_mate_cube
    (κ : TwoSquare U L N V) (κ' : TwoSquare U' L' N' V')
    (γa : TwoSquare U Fa Fc U') (γb : TwoSquare V Fb Fd V')
    (α : L ⋙ Fb ⟶ Fa ⋙ L') (θ : N ⋙ Fd ⟶ Fc ⋙ N')
    (h : ∀ M : B',
      U.map ((conjugateEquiv (a.comp l') (l.comp b) α).app M) ≫
        (mateEquiv l n κ).app (Gb.obj M) ≫ S.map ((mateEquiv b d γb).app M) =
      (mateEquiv a c γa).app (R'.obj M) ≫ Gc.map ((mateEquiv l' n' κ').app M) ≫
        (conjugateEquiv (c.comp n') (n.comp d) θ).app (V'.obj M))
    (M : A) :
    Fd.map (κ.app M) ≫ γb.app (L.obj M) ≫ V'.map (α.app M) =
      θ.app (U.obj M) ≫ N'.map (γa.app M) ≫ κ'.app (Fa.obj M) := by
  have hl := conjugateEquiv_mateEquiv_vcomp (a.comp l') (l.comp b) (n.comp d)
    α (κ ≫ᵥ γb)
  have hr := mateEquiv_conjugateEquiv_vcomp (a.comp l') (c.comp n') (n.comp d)
    (γa ≫ᵥ κ') θ
  have he : (κ ≫ᵥ γb).whiskerLeft α = (γa ≫ᵥ κ').whiskerRight θ := by
    apply (mateEquiv (a.comp l') (n.comp d)).injective
    rw [hl, hr, mateEquiv_hcomp l n b d, mateEquiv_hcomp a c l' n']
    apply NatTrans.ext
    funext M
    simpa only [TwoSquare.whiskerTop_app, TwoSquare.whiskerBottom_app, TwoSquare.hComp_app,
      Functor.comp_map, Functor.comp_obj, Category.assoc] using h M
  have hm := congr_app he M
  simpa only [TwoSquare.whiskerLeft_app, TwoSquare.whiskerRight_app, TwoSquare.vComp_app,
    Functor.comp_obj, Category.assoc] using hm

private theorem mate_app_eq_of_unit
    {E F G H : Type*} [Category E] [Category F] [Category G] [Category H]
    {L₁ : E ⥤ F} {R₁ : F ⥤ E} {L₂ : G ⥤ H} {R₂ : H ⥤ G}
    {V₁ : E ⥤ G} {V₂ : F ⥤ H} (l₁ : L₁ ⊣ R₁) (l₂ : L₂ ⊣ R₂)
    (γ : TwoSquare V₁ L₁ L₂ V₂) (ρ : TwoSquare R₁ V₂ V₁ R₂) (M : E)
    (h : V₁.map (l₁.unit.app M) ≫ ρ.app (L₁.obj M) =
      l₂.unit.app (V₁.obj M) ≫ R₂.map (γ.app M)) :
    ((mateEquiv l₁ l₂).symm ρ).app M = γ.app M := by
  apply (l₂.homEquiv _ _).injective
  simp only [Adjunction.homEquiv_unit]
  exact (unit_mateEquiv_symm l₁ l₂ ρ M).symm.trans h

end Mates

section Tail

variable {ℓ : ℕ} [Fact ℓ.Prime] {𝒪 K : Type u} [CommRing 𝒪] [Field K] [Algebra 𝒪 K]
  (P : CoefficientPresentation ℓ 𝒪 K)

private abbrev AbSh (Z : Scheme.{u}) := Sheaf (Scheme.ProEt.topology Z) Ab.{u + 1}
private abbrev IntegralModAt (Z : Scheme.{u}) := Mod (AbSh Z) (integralRing P Z)
private abbrev integralForget (Z : Scheme.{u}) :=
  Mod.forget (D := AbSh Z) (integralRing P Z)
private abbrev abComparisonAdj (Z : Scheme.{u}) := ProEtale.comparisonAdjunction Ab.{u + 1} Z
private abbrev abComparison (Z : Scheme.{u}) := ProEtale.comparisonUpperStar Ab.{u + 1} Z
private abbrev etaleForget (Z : Scheme.{u}) (A : Type (u + 1)) [CommRing A] :=
  Etale.sheafForget₂ A Z

private theorem comparisonLowerStar_forget_map (Z : Scheme.{u}) (A : Type (u + 1)) [CommRing A]
    {N N' : Sheaf (Scheme.ProEt.topology Z) (ModuleCat.{u + 1} A)} (t : N ⟶ N') :
    (etaleForget Z A).map ((ProEtale.comparisonLowerStar (ModuleCat.{u + 1} A) Z).map t) =
      (ProEtale.comparisonLowerStar Ab.{u + 1} Z).map
        ((sheafCompose (Scheme.ProEt.topology Z) (forget₂ (ModuleCat.{u + 1} A) Ab.{u + 1})).map t) :=
  rfl

local notation "A" => LiftRing 𝒪
local notation "B" => levelCoefficients P
local notation "Λ₀" => Profinite.integersRingObj ℓ P.stage

private def levelTailForgetRight (Z : Scheme.{u}) :
    levelTailRight P Z ⋙ etaleForget Z A ⟶ integralForget P Z ⋙
      ProEtale.comparisonLowerStar Ab.{u + 1} Z :=
  { app := fun _ ↦ 𝟙 _
    naturality := fun _ _ _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm }

/-- The map of abelian pro-étale sheaves from the pullback of a lifted étale level to
the integral realization of that level. -/
def levelTailToAb (Z : Scheme.{u}) :
    etaleForget Z A ⋙ abComparison Z ⟶ levelTail P Z ⋙ integralForget P Z :=
  (mateEquiv (levelTailAdjunction P Z) (abComparisonAdj Z)).symm (levelTailForgetRight P Z)

private theorem integralLevelAbMap_eq_levelTailToAb (Z : Scheme.{u}) (M : ModuleSheaf Z 𝒪) :
    (integralLevelAbMap P Z).app M = (levelTailToAb P Z).app ((sheafLift 𝒪 Z).obj M) := by
  let J := Scheme.ProEt.topology Z
  let N := (sheafLift 𝒪 Z).obj M
  let v := ProEtale.comparisonAdjunction (ModuleCat.{u + 1} A) Z
  let a := abComparisonAdj Z
  let res := sheafComposeAdjunction J
    (ModuleCat.restrictScalarsEquivalenceOfRingEquiv.{u + 1, u + 1, u + 1}
      (levelRingEquiv P)).toAdjunction
  let e := Sheaf.modConstRingSheafEquivalence J B
  let ext := Mod.extendRestrictAdjunction (discreteToIntegral P Z)
  let G := sheafCompose J (forget₂ (ModuleCat.{u + 1} B) Ab.{u + 1})
  let j := G.map (e.counitIso.inv.app
    ((sheafCompose J (ModuleCat.restrictScalars.{u + 1} (levelRingEquiv P).toRingHom)).obj
      ((ProEtale.comparisonUpperStar (ModuleCat.{u + 1} A) Z).obj N)))
  let k := (Mod.forget (D := AbSh Z) (discreteRing P Z)).map
    (ext.unit.app ((discreteLevel P Z).obj M))
  apply (a.homEquiv _ _).injective
  have hr := unit_mateEquiv_symm (levelTailAdjunction P Z) a (levelTailForgetRight P Z) N
  change (etaleForget Z A).map ((levelTailAdjunction P Z).unit.app N) ≫ 𝟙 _ =
    a.homEquiv _ _ ((levelTailToAb P Z).app N) at hr
  change a.homEquiv _ _ ((ProEtale.forgetComparisonIso A Z).hom.app N ≫ j ≫ k) = _
  have hl := a.homEquiv_naturality_right ((ProEtale.forgetComparisonIso A Z).hom.app N) (j ≫ k)
  let F' := ProEtale.comparisonLowerStar Ab.{u + 1} Z
  have hc := (congrArg (a.homEquiv _ _) (ProEtale.forgetComparisonIso_hom A Z N)).trans
    (Equiv.apply_symm_apply _ _)
  refine hl.trans ((congrArg (· ≫ F'.map (j ≫ k)) hc).trans ?_)
  refine Eq.trans ?_ ((Category.comp_id _).symm.trans hr)
  change _ = (etaleForget Z A).map
    ((v.comp (res.comp (e.symm.toAdjunction.comp ext))).unit.app N)
  simp only [Adjunction.comp_unit_app, Functor.map_comp]
  simp only [comparisonLowerStar_forget_map]
  rfl

variable {X Y : Scheme.{u}} (f : Y ⟶ X)

private abbrev etaleAdj := Etale.upperStarLowerStarAdjunction (ModuleCat.{u + 1} A) f
private abbrev etaleAbAdj := Etale.upperStarLowerStarAdjunction Ab.{u + 1} f
private abbrev proEtaleAbAdj := ProEtale.upperStarLowerStarAdjunction Ab.{u + 1} f
private abbrev integralAdj := upperStarLowerStarAdjunction Λ₀ f
private abbrev etalePull := Etale.upperStar (ModuleCat.{u + 1} A) f
private abbrev proEtaleAbPull := ProEtale.upperStar Ab.{u + 1} f

private theorem etale_forget_mate_app
    (M : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} A)) :
    (mateEquiv (etaleAdj (𝒪 := 𝒪) f) (etaleAbAdj f) (Etale.upperStarForget₂ A f)).app M =
      𝟙 _ := by
  unfold Etale.upperStarForget₂
  rw [Equiv.apply_symm_apply]
  rfl

private theorem integral_forget_mate_app (M : IntegralModAt P Y) :
    (mateEquiv (integralAdj P f) (proEtaleAbAdj f) (upperStarForgetIso Λ₀ f).hom).app M = 𝟙 _ := by
  let r : TwoSquare (lowerStar Λ₀ f) (integralForget P Y) (integralForget P X)
      (ProEtale.lowerStar Ab.{u + 1} f) := (lowerStarForgetIso Λ₀ f).inv
  have h : (mateEquiv (integralAdj P f) (proEtaleAbAdj f)).symm r =
      (upperStarForgetIso Λ₀ f).hom := by
    apply NatTrans.ext
    funext N
    refine mate_app_eq_of_unit (integralAdj P f) (proEtaleAbAdj f) _ r N ?_
    exact upperStarLowerStarAdjunction_unit_app_hom Λ₀ f N
  rw [← h, Equiv.apply_symm_apply]
  rfl

private theorem lowerStarCompComparisonLowerStarIso_inv_app_eq
    (N : Sheaf (Scheme.ProEt.topology Y) (ModuleCat.{u + 1} A)) :
    (ProEtale.lowerStarCompComparisonLowerStarIso f (ModuleCat.{u + 1} A)).inv.app N = 𝟙 _ := by
  apply (sheafToPresheaf _ _).map_injective
  refine NatTrans.ext (funext fun W ↦ ?_)
  dsimp only [ProEtale.lowerStarCompComparisonLowerStarIso, ProEtale.toProEtCompOverPullbackIso,
    ProEtale.lowerStar, Etale.lowerStar, GrothendieckTopology.lowerStar, ProEtale.comparisonLowerStar,
    Functor.sheafPushforwardContinuousComp', Functor.sheafPushforwardContinuousComp,
    Functor.sheafPushforwardContinuousIso, Functor.sheafPushforwardContinuousNatTrans]
  simp only [Functor.comp_obj, ObjectProperty.ι_obj, Iso.refl_symm, Iso.refl_trans,
    Iso.trans_inv, Iso.refl_inv, NatTrans.comp_app, NatTrans.id_app, ObjectProperty.ι_map,
    ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.id_hom, Functor.op_obj,
    Functor.whiskerRight_app, NatTrans.op_app, NatIso.ofComponents_hom_app,
    Iso.refl_hom, CategoryTheory.op_id]
  exact N.obj.map_id _

private theorem levelTailRightPushforwardIso_forget_inv_app (M : IntegralModAt P Y) :
    (etaleForget X A).map ((levelTailRightPushforwardIso P f).inv.app M) = 𝟙 _ := by
  simp only [levelTailRightPushforwardIso, Iso.trans_inv, Functor.isoWhiskerLeft_inv,
    Functor.isoWhiskerRight_inv, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, lowerStarCompComparisonLowerStarIso_inv_app_eq f]
  ext W x
  rfl

private theorem levelTailToAb_upperStar
    (M : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} A)) :
    (proEtaleAbPull f).map ((levelTailToAb P X).app M) ≫
        (upperStarForgetIso Λ₀ f).hom.app ((levelTail P X).obj M) ≫
        (integralForget P Y).map ((levelTailUpperStarIso P f).inv.app M) =
      (ProEtale.comparisonUpperStarUpperStarIso Ab.{u + 1} f).hom.app ((etaleForget X A).obj M) ≫
        (abComparison Y).map ((Etale.upperStarForget₂ A f).app M) ≫
        (levelTailToAb P Y).app ((etalePull (𝒪 := 𝒪) f).obj M) := by
  let a := etaleAdj (𝒪 := 𝒪) f
  let b := integralAdj P f
  let c := etaleAbAdj f
  let d := proEtaleAbAdj f
  let l := levelTailAdjunction P X
  let l' := levelTailAdjunction P Y
  let n := abComparisonAdj X
  let n' := abComparisonAdj Y
  let α := (levelTailUpperStarIso P f).inv
  let θ := (ProEtale.comparisonUpperStarUpperStarIso Ab.{u + 1} f).hom
  have ha : conjugateEquiv (a.comp l') (l.comp b) α = (levelTailRightPushforwardIso P f).inv :=
    Equiv.apply_symm_apply _ _
  have ht : conjugateEquiv (c.comp n') (n.comp d) θ =
      (ProEtale.lowerStarComparisonLowerStarIso Ab.{u + 1} f).inv :=
    Equiv.apply_symm_apply _ _
  refine inverse_image_mate_cube l l' n n' a b c d (levelTailToAb P X) (levelTailToAb P Y)
    (Etale.upperStarForget₂ A f) (upperStarForgetIso Λ₀ f).hom α θ ?_ M
  intro M
  have hX : mateEquiv l n (levelTailToAb P X) = levelTailForgetRight P X := Equiv.apply_symm_apply _ _
  have hY : mateEquiv l' n' (levelTailToAb P Y) = levelTailForgetRight P Y := Equiv.apply_symm_apply _ _
  have ha' := congr_app ha M
  have ht' : (conjugateEquiv (c.comp n') (n.comp d) θ).app ((integralForget P Y).obj M) = 𝟙 _ :=
    congr_app ht _
  have hX' : (mateEquiv l n (levelTailToAb P X)).app ((lowerStar Λ₀ f).obj M) = 𝟙 _ :=
    congr_app hX _
  have hY' : (mateEquiv l' n' (levelTailToAb P Y)).app M = 𝟙 _ := congr_app hY M
  rw [ha', ht', hX', hY', etale_forget_mate_app f, integral_forget_mate_app P f]
  rw [levelTailRightPushforwardIso_forget_inv_app P f M]
  have hc := (ProEtale.comparisonLowerStar Ab.{u + 1} X).map_id
    ((integralForget P X).obj ((lowerStar Λ₀ f).obj M))
  erw [hc]
  rfl

private theorem liftUpperStarMate_eq_inverseImageLiftUpperStarIso :
    liftUpperStarMate 𝒪 f = (inverseImageLiftUpperStarIso 𝒪 f).inv := by
  apply (mateEquiv (inverseImageAdjunction f 𝒪) (etaleAdj (𝒪 := 𝒪) f)).injective
  rw [liftUpperStarMate, Equiv.apply_symm_apply]
  exact (mate_liftComparisonSquare 𝒪 f).symm

/-- The map to a realized integral level commutes with inverse image after forgetting to
abelian pro-étale sheaves. -/
theorem integralLevelAbMap_pullback (M : ModuleSheaf X 𝒪) :
    (proEtaleAbPull f).map ((integralLevelAbMap P X).app M) ≫
        (upperStarForgetIso Λ₀ f).hom.app ((integralLevel P X).obj M) ≫
        (integralForget P Y).map ((integralLevelUpperStarIso P f).hom.app M) =
      (proEtaleFunctorUpperStar f 𝒪).app M ≫
        (integralLevelAbMap P Y).app ((inverseImage f 𝒪).obj M) := by
  let ψ := (liftUpperStarMate 𝒪 f).app M
  let N := (sheafLift 𝒪 X).obj M
  let d := (levelTailUpperStarIso P f).inv.app N
  have hd : (integralLevelUpperStarIso P f).hom.app M = d ≫ (levelTail P Y).map ψ := by
    dsimp only [ψ]
    rw [liftUpperStarMate_eq_inverseImageLiftUpperStarIso f]
    simp only [integralLevelUpperStarIso, d, N, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
      Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app,
      Functor.whiskerRight_app, Functor.associator_hom_app, Functor.associator_inv_app,
      Category.id_comp, Category.comp_id]
    exact Category.id_comp _
  have hψ := (levelTailToAb P Y).naturality ψ
  simp only [Functor.comp_map] at hψ
  change (abComparison Y).map ((etaleForget Y A).map ψ) ≫
      (levelTailToAb P Y).app ((sheafLift 𝒪 Y).obj ((inverseImage f 𝒪).obj M)) =
    (levelTailToAb P Y).app ((etalePull (𝒪 := 𝒪) f).obj N) ≫
      (integralForget P Y).map ((levelTail P Y).map ψ) at hψ
  have h := levelTailToAb_upperStar P f N
  rw [integralLevelAbMap_eq_levelTailToAb P X M, integralLevelAbMap_eq_levelTailToAb P Y, hd]
  have hh := congrArg (· ≫ (integralForget P Y).map ((levelTail P Y).map ψ)) h
  simp only [Category.assoc] at hh
  rw [← hψ] at hh
  change _ = (ProEtale.comparisonUpperStarUpperStarIso Ab.{u + 1} f).hom.app ((etaleForget X A).obj N) ≫
    (abComparison Y).map ((Etale.upperStarForget₂ A f).app N ≫ (etaleForget Y A).map ψ) ≫
    (levelTailToAb P Y).app ((sheafLift 𝒪 Y).obj ((inverseImage f 𝒪).obj M))
  rw [(abComparison Y).map_comp, Category.assoc, (integralForget P Y).map_comp]
  exact hh

end Tail

end Langlands.Geometry.LambdaAdicRealization
