import Langlands.Geometry.LambdaAdicIntegralCohomologyExt
import Langlands.Geometry.EtaleProEtaleCohomologyComparison
import WeilConjectures.AlgebraicGeometry.ComparisonForgetScalars
import WeilConjectures.SixFunctors.ProEtale.Adic.ForgetAbRightDerivedLowerStar
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.PushIntegralFlat

/-!
# Integral cohomology of finite étale levels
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
open EtaleProEtaleCohomologyComparison
open Langlands.Cohomology.EtaleSmoothProperInertia (unitSheaf)
open _root_.CategoryTheory.MonObj
open scoped _root_.CategoryTheory.Obj

attribute [local instance 30000] cohomologyPullbackReductionDerived
attribute [local instance high] hasExt_moduleSheaf hasExt_sheafProEtAb

variable {ℓ : ℕ} [Fact ℓ.Prime] {𝒪 K : Type u} [CommRing 𝒪] [Field K] [Algebra 𝒪 K]
  (P : CoefficientPresentation ℓ 𝒪 K) (X : Scheme.{u})

local notation "AbSh" => Sheaf (Scheme.ProEt.topology X) _
local notation "IntMod" => Mod AbSh (integralRing P X)
local notation "U" => Mod.regular (integralRing P X)

/-- In the abelian sheaf underlying the regular integral module, the class of `1` is
the monoid unit. -/
def integralAbelianUnit : ProEtale.constantIntSheaf X ⟶ (Mod.forget (integralRing P X)).obj U :=
  (asIso (Functor.LaxMonoidal.ε (presheafToSheaf (Scheme.ProEt.topology X) Ab.{u + 1}))).inv ≫
    η[integralRing P X]

/-- From Ext over the integral ring to cohomology of the underlying abelian sheaf. -/
def integralExtToProEtaleH (N : IntMod) (i : ℕ) :
    Ext.{u + 1} U N i →+ Sheaf.H ((Mod.forget (integralRing P X)).obj N) i :=
  (Mod.forget (integralRing P X)).mapExtComp (integralAbelianUnit P X) N i

theorem bijective_integralExtToProEtaleH (N : IntMod) (i : ℕ) :
    Function.Bijective (integralExtToProEtaleH P X N i) := by
  have : PreservesFiniteLimits (tensorLeft (integralRing P X)) :=
    preservesFiniteLimits_tensorLeft_padicIntegersRingObj_of_algebra ℓ P.stage.1 X
  have : (Mod.forget (integralRing P X)).PreservesInjectiveObjects :=
    Mod.preservesInjectiveObjects_forget _
  refine (Mod.forget (integralRing P X)).bijective_mapExtComp _
    (fun N' ↦ ?_) (fun _ _ _ ↦ inferInstance) N i
  have h := (Mod.regularHomAddEquiv N').bijective
  let e := (asIso (Functor.LaxMonoidal.ε (presheafToSheaf
    (Scheme.ProEt.topology X) Ab.{u + 1})))
  have he : Function.Bijective (fun f : U ⟶ N' ↦
      integralAbelianUnit P X ≫ (Mod.forget (integralRing P X)).map f) := by
    simpa only [Function.comp_def, Mod.regularHomAddEquiv_apply, integralAbelianUnit, e,
      Iso.homCongr_apply, Iso.refl_hom, Category.comp_id, Category.assoc, Mod.forget_map] using
      ((e.homCongr (Iso.refl N'.X)).bijective.comp h)
  have hh : (Mod.forget (integralRing P X)).mapExtComp (integralAbelianUnit P X) N' 0 ∘ Ext.mk₀ =
      Ext.mk₀ ∘ (fun f : U ⟶ N' ↦ integralAbelianUnit P X ≫
        (Mod.forget (integralRing P X)).map f) := by
    funext f
    rw [Function.comp_apply, Functor.mapExtComp_apply, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀]
    rfl
  have hb := (Ext.mk₀_bijective _ _).comp he
  rw [← hh] at hb
  exact (Function.Bijective.of_comp_iff _ (Ext.mk₀_bijective _ _)).1 hb

local notation "A" => LiftRing 𝒪
local notation "B" => levelCoefficients P
local notation "J" => Scheme.ProEt.topology X

/-- Forgetting the discrete module structure on a level yields the pullback of its
underlying abelian étale sheaf after universe lift. -/
def discreteLevelAbIso :
    proEtaleFunctor 𝒪 X ≅ discreteLevel P X ⋙
      Mod.forget (D := Sheaf J Ab.{u + 1}) (discreteRing P X) := by
  let e := Sheaf.modConstRingSheafEquivalence J B
  let L := sheafLift 𝒪 X
  let V := ProEtale.comparisonUpperStar (ModuleCat.{u + 1} A) X
  let R := sheafCompose J (ModuleCat.restrictScalars.{u + 1} (levelRingEquiv P).toRingHom)
  let F := sheafCompose J (forget₂ (ModuleCat.{u + 1} B) Ab.{u + 1})
  let eforget : sheafCompose J (forget₂ (ModuleCat.{u + 1} A) Ab.{u + 1}) ≅ R ⋙ F :=
    Iso.refl _
  exact Functor.isoWhiskerLeft L (ProEtale.forgetComparisonIso A X) ≪≫
    Functor.isoWhiskerLeft (L ⋙ V) eforget ≪≫
    Functor.isoWhiskerLeft (L ⋙ V ⋙ R) (Functor.isoWhiskerRight e.counitIso.symm F)

/-- The map of abelian pro-étale sheaves from the discrete to the integral level. -/
def integralLevelAbMap :
    proEtaleFunctor 𝒪 X ⟶ integralLevel P X ⋙ Mod.forget (integralRing P X) :=
  (discreteLevelAbIso P X).hom ≫ Functor.whiskerRight (levelUnit P X)
    (Mod.forget (D := Sheaf J Ab.{u + 1}) (discreteRing P X))

theorem isIso_integralLevelAbMap_app (N : ModuleSheaf X 𝒪) (hN : IsIso ((levelUnit P X).app N)) :
    IsIso ((integralLevelAbMap P X).app N) := by
  have : IsIso ((Mod.forget (D := Sheaf J Ab.{u + 1})
    (discreteRing P X)).map ((levelUnit P X).app N)) :=
    Functor.map_isIso _ _
  exact IsIso.comp_isIso' (inferInstance : IsIso ((discreteLevelAbIso P X).hom.app N)) this

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω]

local notation "HInt[" Y "," q "]" => DerivedCategory.singleFunctor _ 0 ⋙
  integralPushforwardCohomology P Y q

/-- The two descriptions of the cohomology of an integral level as cohomology of its
underlying abelian sheaf. -/
def integralLevelCohomologyToAb (Y : SeparatedFiniteType Ω) (q : ℕ)
    (N : ModuleSheaf Y.base.left 𝒪) :
    ((DerivedCategory.singleFunctor _ 0 ⋙ integralPushforwardCohomology P Y q).obj
      ((integralLevel P Y.base.left).obj N)) ≃+
        Sheaf.H ((Mod.forget (integralRing P Y.base.left)).obj ((integralLevel P Y.base.left).obj N)) q :=
  (integralPushforwardCohomologyExtEquiv P Y q _).trans
    (AddEquiv.ofBijective _ (bijective_integralExtToProEtaleH P Y.base.left _ q))

set_option quotPrecheck false in
local notation "EAb[" q "," N "]" => (EtaleCohomologyExt.cohomologyExtIso N q).addCommGroupIsoToAddEquiv

/-- The finite-level comparison on underlying additive groups, defined on all coefficient
sheaves by the cohomology comparison and the unit of scalar extension. -/
def integralLevelCohomologyAddHom (Y : SeparatedFiniteType Ω) (q : ℕ)
    (N : ModuleSheaf Y.base.left 𝒪) :
    (cohomology Y.base.left 𝒪 q).obj N →+
      HInt[Y, q].obj ((integralLevel P Y.base.left).obj N) :=
  (integralLevelCohomologyToAb P Y q N).symm.toAddMonoidHom.comp
    ((Sheaf.H.map ((integralLevelAbMap P Y.base.left).app N) q).comp
      ((extToProEtaleH 𝒪 Y.base.left N q).comp
        (EAb[q, N].toAddMonoidHom.comp AddEquiv.ulift.symm.toAddMonoidHom)))

/-- The comparison to abelian cohomology carries a coefficient morphism to the induced
map of abelian cohomology groups. -/
theorem integralLevelCohomologyToAb_naturality (Y : SeparatedFiniteType Ω) (q : ℕ)
    {N N' : ModuleSheaf Y.base.left 𝒪} (f : N ⟶ N')
    (x : HInt[Y, q].obj ((integralLevel P Y.base.left).obj N)) :
    integralLevelCohomologyToAb P Y q N' (HInt[Y, q].map ((integralLevel P Y.base.left).map f) x) =
      Sheaf.H.map ((integralLevel P Y.base.left ⋙ Mod.forget (integralRing P Y.base.left)).map f) q
        (integralLevelCohomologyToAb P Y q N x) := by
  simp only [integralLevelCohomologyToAb, AddEquiv.trans_apply, AddEquiv.ofBijective_apply,
    integralExtToProEtaleH, Sheaf.H.map_apply]
  rw [integralPushforwardCohomologyExtEquiv_naturality, Functor.mapExtComp_comp_mk₀]
  rfl

set_option maxHeartbeats 600000 in
/-- The finite-level comparison on underlying additive groups is natural in the level. -/
theorem integralLevelCohomologyAddHom_naturality (Y : SeparatedFiniteType Ω) (q : ℕ)
    {N N' : ModuleSheaf Y.base.left 𝒪} (f : N ⟶ N') (x : (cohomology Y.base.left 𝒪 q).obj N) :
    integralLevelCohomologyAddHom P Y q N' ((cohomology Y.base.left 𝒪 q).map f x) =
      HInt[Y, q].map ((integralLevel P Y.base.left).map f) (integralLevelCohomologyAddHom P Y q N x) := by
  apply (integralLevelCohomologyToAb P Y q N').injective
  rw [integralLevelCohomologyToAb_naturality]
  simp only [integralLevelCohomologyAddHom, AddMonoidHom.comp_apply, AddEquiv.toAddMonoidHom_eq_coe,
    AddMonoidHom.coe_ofClass,
    AddEquiv.apply_symm_apply]
  change Sheaf.H.map _ q (extToProEtaleH _ _ _ q
      ((EtaleCohomologyExt.cohomologyExtIso N' q).hom (ULift.up ((cohomology _ _ q).map f x)))) =
    Sheaf.H.map _ q (Sheaf.H.map _ q (extToProEtaleH _ _ _ q
      ((EtaleCohomologyExt.cohomologyExtIso N q).hom (ULift.up x))))
  have h := ConcreteCategory.congr_hom (EtaleCohomologyExt.cohomologyExtIso_naturality f q)
    (ULift.up x)
  change (EtaleCohomologyExt.cohomologyExtIso N' q).hom (ULift.up ((cohomology _ _ q).map f x)) =
    ((EtaleCohomologyExt.cohomologyExtIso N q).hom (ULift.up x)).comp (Ext.mk₀ f) (add_zero q) at h
  rw [h]
  simp only [extToProEtaleH, Functor.mapExtComp_comp_mk₀, ← Sheaf.H.map_apply, ← Sheaf.H.map_comp_apply]
  exact congrArg (fun g ↦ Sheaf.H.map g q (extToProEtaleH _ _ _ q
    ((EtaleCohomologyExt.cohomologyExtIso N q).hom (ULift.up x))))
    ((integralLevelAbMap P Y.base.left).naturality f)

theorem bijective_integralLevelCohomologyAddHom (Y : SeparatedFiniteType Ω)
    [CompactSpace Y.base.left] [QuasiSeparatedSpace Y.base.left] (q : ℕ)
    (N : ModuleSheaf Y.base.left 𝒪) (hN : IsIso ((levelUnit P Y.base.left).app N)) :
    Function.Bijective (integralLevelCohomologyAddHom P Y q N) := by
  have := isIso_integralLevelAbMap_app P Y.base.left N hN
  let e := (Sheaf.functorH (Scheme.ProEt.topology Y.base.left) q).mapIso
    (asIso ((integralLevelAbMap P Y.base.left).app N))
  exact (integralLevelCohomologyToAb P Y q N).symm.bijective.comp
    (e.addCommGroupIsoToAddEquiv.bijective.comp
      ((bijective_extToProEtaleH 𝒪 Y.base.left N q).comp
        (EAb[q, N].bijective.comp AddEquiv.ulift.symm.bijective)))

/-- Cohomology of an étale level and of its integral pro-étale realization agree on
underlying abelian groups. -/
def integralLevelCohomologyAddEquiv (Y : SeparatedFiniteType Ω)
    [CompactSpace Y.base.left] [QuasiSeparatedSpace Y.base.left] (q : ℕ)
    (N : ModuleSheaf Y.base.left 𝒪) (hN : IsIso ((levelUnit P Y.base.left).app N)) :
    (cohomology Y.base.left 𝒪 q).obj N ≃+
      ((DerivedCategory.singleFunctor _ 0 ⋙ integralPushforwardCohomology P Y q).obj
        ((integralLevel P Y.base.left).obj N)) :=
  AddEquiv.ofBijective _ (bijective_integralLevelCohomologyAddHom P Y q N hN)

end Langlands.Geometry.LambdaAdicRealization
