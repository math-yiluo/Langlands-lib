import Langlands.Geometry.LambdaAdicIntegralDerivedPullbackExt
import Langlands.Geometry.LambdaAdicIntegralForgetPullback
import Langlands.Geometry.LambdaAdicLevelAbelianPullback
import Langlands.Geometry.LambdaAdicIntegralTowerPullback

/-!
# Pullback of integral cohomology at one étale level
-/

noncomputable section

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 2000

namespace Langlands.Geometry.LambdaAdicRealization

open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Abelian
open _root_.AlgebraicGeometry.ProEtale.CondensedRing
open EtaleDerivedSections EtaleInverseImage EtaleDerivedGlobalPullback
open EtaleProEtaleCohomologyComparison

attribute [local instance 30000] cohomologyPullbackReductionDerived
attribute [local instance high] hasExt_moduleSheaf hasExt_sheafProEtAb

private abbrev AbSh (Z : Scheme.{u}) := Sheaf (Scheme.ProEt.topology Z) Ab.{u + 1}
private abbrev abPull {X Y : Scheme.{u}} (f : Y ⟶ X) := ProEtale.upperStar Ab.{u + 1} f

private theorem ab_cohomologyMap_naturality {X Y : Scheme.{u}} (f : Y ⟶ X)
    {N N' : AbSh X} (b : N ⟶ N') (q : ℕ) (x : Sheaf.H N q) :
    ProEtale.cohomologyMap f N' q (Sheaf.H.map b q x) =
      Sheaf.H.map ((abPull f).map b) q (ProEtale.cohomologyMap f N q x) :=
  Functor.mapExtComp_comp_mk₀ _ (ProEtale.upperStarConstantIntIso f).hom b x

private theorem ab_cohomologyMap_square {X Y : Scheme.{u}} (f : Y ⟶ X)
    {N N' : AbSh X} {M M' : AbSh Y} (u : N ⟶ N') (v : M ⟶ M')
    (a : (abPull f).obj N ⟶ M) (b : (abPull f).obj N' ⟶ M')
    (h : (abPull f).map u ≫ b = a ≫ v) (q : ℕ) (x : Sheaf.H N q) :
    Sheaf.H.map v q (Sheaf.H.map a q (ProEtale.cohomologyMap f _ q x)) =
      Sheaf.H.map b q (ProEtale.cohomologyMap f _ q (Sheaf.H.map u q x)) := by
  rw [ab_cohomologyMap_naturality, ← Sheaf.H.map_comp_apply, ← Sheaf.H.map_comp_apply, h]

variable {ℓ : ℕ} [Fact ℓ.Prime] {𝒪 K : Type u} [CommRing 𝒪] [Field K] [Algebra 𝒪 K]
  (P : CoefficientPresentation ℓ 𝒪 K) {Ω : Type u} [Field Ω] [IsSepClosed Ω]

local notation "Λ₀" => Profinite.integersRingObj ℓ P.stage
local notation "V" Z => Mod.forget (D := AbSh Z) (integralRing P Z)
private abbrev IntegralModAt (Z : Scheme.{u}) := Mod (AbSh Z) (integralRing P Z)

private def integralAbelianCohomologyPullback {X Y : Scheme.{u}} (f : Y ⟶ X)
    {N : IntegralModAt P X} {N' : IntegralModAt P Y}
    (d : (upperStar Λ₀ f).obj N ⟶ N') (q : ℕ) :
    Sheaf.H ((V X).obj N) q →+ Sheaf.H ((V Y).obj N') q :=
  (Sheaf.H.map ((upperStarForgetIso Λ₀ f).hom.app N ≫ (V Y).map d) q).comp
    (ProEtale.cohomologyMap f ((V X).obj N) q)

private theorem integralLevelCohomologyToAb_addHom (X : SeparatedFiniteType Ω)
    (M : ModuleSheaf X.base.left 𝒪) (q : ℕ) (x : (cohomology X.base.left 𝒪 q).obj M) :
    integralLevelCohomologyToAb P X q M (integralLevelCohomologyAddHom P X q M x) =
      Sheaf.H.map ((integralLevelAbMap P X.base.left).app M) q
        (extToProEtaleH 𝒪 X.base.left M q ((EtaleCohomologyExt.cohomologyExtIso M q).hom (ULift.up x))) := by
  simp only [integralLevelCohomologyAddHom, AddMonoidHom.comp_apply, AddEquiv.toAddMonoidHom_eq_coe,
    AddMonoidHom.coe_ofClass, AddEquiv.apply_symm_apply]
  rfl

private theorem etaleLevelCohomology_toAb_pullback {X Y : Scheme.{u}} (f : Y ⟶ X)
    (q : ℕ) (M : ModuleSheaf X 𝒪) (x : (cohomology X 𝒪 q).obj M) :
    extToProEtaleH 𝒪 Y ((inverseImage f 𝒪).obj M) q
      ((EtaleCohomologyExt.cohomologyExtIso ((inverseImage f 𝒪).obj M) q).hom
        (ULift.up ((cohomologyPullback f 𝒪 q).app M x))) =
      Sheaf.H.map ((proEtaleFunctorUpperStar f 𝒪).app M) q
        (ProEtale.cohomologyMap f _ q
          (extToProEtaleH 𝒪 X M q ((EtaleCohomologyExt.cohomologyExtIso M q).hom (ULift.up x)))) := by
  have he := EtaleCohomologyExt.cohomologyExtIso_cohomologyPullback (g := f) (R := 𝒪) M q x
  let e := (EtaleCohomologyExt.cohomologyExtIso M q).hom (ULift.up x)
  exact (congrArg (extToProEtaleH 𝒪 Y ((inverseImage f 𝒪).obj M) q) he).trans
    (extToProEtaleH_inverseImage f 𝒪 M q e)

private theorem integralLevelCohomology_toAb_pullback {X Y : SeparatedFiniteType Ω}
    (g : Y.base ⟶ X.base) (q : ℕ) (M : ModuleSheaf X.base.left 𝒪) (M' : ModuleSheaf Y.base.left 𝒪)
    (d : (upperStar Λ₀ g.left).obj ((integralLevel P X.base.left).obj M) ⟶
      (integralLevel P Y.base.left).obj M')
    (y : (DerivedCategory.singleFunctor _ 0 ⋙ integralPushforwardCohomology P X q).obj
      ((integralLevel P X.base.left).obj M)) :
    integralLevelCohomologyToAb P Y q M' (integralPushforwardPullback P g
      ((singleUpperStarIso P g.left).hom.app ((integralLevel P X.base.left).obj M) ≫
        (DerivedCategory.singleFunctor _ 0).map d) q y) =
      integralAbelianCohomologyPullback P g.left d q (integralLevelCohomologyToAb P X q M y) := by
  let N := (integralLevel P X.base.left).obj M
  let N' := (integralLevel P Y.base.left).obj M'
  have hreg : upperStarRegularIso Λ₀ g.left = upperStarObjRegularIso Λ₀ g.left :=
    Iso.ext (upperStarRegularIso_hom_eq_objRegularIso Λ₀ g.left)
  have hder := integralPushforwardCohomologyExtEquiv_pullback P g q d y
  rw [hreg] at hder
  have hab := integralExtToProEtaleH_pullback g.left P d q
    (integralPushforwardCohomologyExtEquiv P X q N y)
  exact (congrArg (integralExtToProEtaleH P Y.base.left N' q) hder).trans hab.symm

/-- The canonical morphism from derived inverse image of an integral level to the
integral level of the étale inverse image, both using degree-zero coefficients. -/
abbrev integralLevelInverseImageHom {X Y : Scheme.{u}} (f : Y ⟶ X) (M : ModuleSheaf X 𝒪) :
    ((DerivedCategory.singleFunctor _ 0 ⋙ (upperStar Λ₀ f).leftDerivedFunctor).obj
      ((integralLevel P X).obj M)) ⟶
    (DerivedCategory.singleFunctor (Mod (AbSh Y) (integralRing P Y)) 0).obj
      ((integralLevel P Y).obj ((inverseImage f 𝒪).obj M)) :=
  (singleUpperStarIso P f).hom.app ((integralLevel P X).obj M) ≫
    (DerivedCategory.singleFunctor _ 0).map ((integralLevelUpperStarIso P f).hom.app M)

private theorem integralAbelianCohomologyPullback_level {X Y : Scheme.{u}} (f : Y ⟶ X)
    (M : ModuleSheaf X 𝒪) (q : ℕ) (x : Sheaf.H ((proEtaleFunctor 𝒪 X).obj M) q) :
    integralAbelianCohomologyPullback P f ((integralLevelUpperStarIso P f).hom.app M) q
      (Sheaf.H.map ((integralLevelAbMap P X).app M) q x) =
    Sheaf.H.map ((integralLevelAbMap P Y).app ((inverseImage f 𝒪).obj M)) q
      (Sheaf.H.map ((proEtaleFunctorUpperStar f 𝒪).app M) q
        (ProEtale.cohomologyMap f _ q x)) := by
  let d := (integralLevelUpperStarIso P f).hom.app M
  let w := (upperStarForgetIso Λ₀ f).hom.app ((integralLevel P X).obj M) ≫ (V Y).map d
  exact (ab_cohomologyMap_square f ((integralLevelAbMap P X).app M)
    ((integralLevelAbMap P Y).app ((inverseImage f 𝒪).obj M))
    ((proEtaleFunctorUpperStar f 𝒪).app M) w
    (by simpa only [w, Category.assoc] using integralLevelAbMap_pullback P f M) q x).symm

private theorem integralLevelCohomologyToAb_pullback_addHom {X Y : SeparatedFiniteType Ω}
    (g : Y.base ⟶ X.base) (q : ℕ) (M : ModuleSheaf X.base.left 𝒪) (M' : ModuleSheaf Y.base.left 𝒪)
    (d : (upperStar Λ₀ g.left).obj ((integralLevel P X.base.left).obj M) ⟶
      (integralLevel P Y.base.left).obj M')
    (x : (cohomology X.base.left 𝒪 q).obj M) :
    integralLevelCohomologyToAb P Y q M'
      (integralPushforwardPullback P g
        ((singleUpperStarIso P g.left).hom.app ((integralLevel P X.base.left).obj M) ≫
          (DerivedCategory.singleFunctor _ 0).map d) q
        (integralLevelCohomologyAddHom P X q M x)) =
    integralAbelianCohomologyPullback P g.left d q
      (Sheaf.H.map ((integralLevelAbMap P X.base.left).app M) q
        (extToProEtaleH 𝒪 X.base.left M q ((EtaleCohomologyExt.cohomologyExtIso M q).hom (ULift.up x)))) := by
  have hr := integralLevelCohomology_toAb_pullback P g q M M' d
    (integralLevelCohomologyAddHom P X q M x)
  exact hr.trans (congrArg (integralAbelianCohomologyPullback P g.left d q)
    (integralLevelCohomologyToAb_addHom P X M q x))

private theorem eq_of_injective_chain {A B : Type*} (f : A → B) (hf : Function.Injective f)
    {x y : A} {z z' : B} (hx : f x = z) (hz : z = z') (hy : f y = z') : x = y :=
  hf (hx.trans (hz.trans hy.symm))

private theorem integralLevelCohomologyAddHom_upperStar {X Y : SeparatedFiniteType Ω}
    (g : Y.base ⟶ X.base) (q : ℕ) (M : ModuleSheaf X.base.left 𝒪)
    (x : (cohomology X.base.left 𝒪 q).obj M) :
    integralLevelCohomologyAddHom P Y q ((inverseImage g.left 𝒪).obj M)
      ((cohomologyPullback g.left 𝒪 q).app M x) =
    integralPushforwardPullback P g (integralLevelInverseImageHom P g.left M)
      q (integralLevelCohomologyAddHom P X q M x) := by
  let M' := (inverseImage g.left 𝒪).obj M
  let x' := (cohomologyPullback g.left 𝒪 q).app M x
  have h1 := integralLevelCohomologyToAb_addHom P Y M' q x'
  have h2 := congrArg (Sheaf.H.map ((integralLevelAbMap P Y.base.left).app M') q)
    (etaleLevelCohomology_toAb_pullback g.left q M x)
  let e := (EtaleCohomologyExt.cohomologyExtIso M q).hom (ULift.up x)
  let h := extToProEtaleH 𝒪 X.base.left M q e
  have h3 := (integralLevelCohomologyToAb_pullback_addHom P g q M M'
      ((integralLevelUpperStarIso P g.left).hom.app M) x).trans
    (integralAbelianCohomologyPullback_level P g.left M q h)
  let t := integralLevelCohomologyToAb P Y q M'
  exact eq_of_injective_chain t t.injective h1 h2 h3

private theorem stageLift_map_down {A B : ModuleCat.{u} 𝒪} (f : A ⟶ B)
    (x : (stageLift P).obj A) : (((stageLift P).map f).hom x).down = f x.down := rfl

private theorem integralLevelCohomologyMap_app_apply (X : SeparatedFiniteType Ω)
    (M : ModuleSheaf X.base.left 𝒪) (q : ℕ) (x : (cohomology X.base.left 𝒪 q ⋙ stageLift P).obj M) :
    ((integralLevelCohomologyMap P X q).app M).hom x =
      integralLevelCohomologyAddHom P X q M x.down := rfl

private theorem integralLevelCohomologyMap_upperStar {X Y : SeparatedFiniteType Ω}
    (g : Y.base ⟶ X.base) (q : ℕ) (M : ModuleSheaf X.base.left 𝒪) :
    (stageLift P).map ((cohomologyPullback g.left 𝒪 q).app M) ≫
        (integralLevelCohomologyMap P Y q).app ((inverseImage g.left 𝒪).obj M) =
      (integralLevelCohomologyMap P X q).app M ≫
        integralPushforwardPullback P g (integralLevelInverseImageHom P g.left M) q := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  let f := (cohomologyPullback g.left 𝒪 q).app M
  let M' := (inverseImage g.left 𝒪).obj M
  let z := ((stageLift P).map f).hom x
  have hl := integralLevelCohomologyMap_app_apply P Y M' q z
  have hr := integralLevelCohomologyMap_app_apply P X M q x
  have hz := congrArg (integralLevelCohomologyAddHom P Y q M') (stageLift_map_down P f x)
  have h := integralLevelCohomologyAddHom_upperStar P g q M x.down
  have hp := congrArg (integralPushforwardPullback P g (integralLevelInverseImageHom P g.left M) q) hr
  exact hl.trans (hz.trans (h.trans hp.symm))

private theorem coefficient_square {C : Type*} [Category C] {A B D E F : C}
    (a : A ⟶ B) (b : B ⟶ D) (c : D ⟶ F) (e : B ⟶ E) (f : E ⟶ F) (u : A ⟶ E)
    {l r : A ⟶ F} (hL : l = (a ≫ b) ≫ c) (hN : b ≫ c = e ≫ f)
    (h : a ≫ e = u) (hR : r = u ≫ f) : l = r := by
  rw [hL, hR, Category.assoc, hN, ← Category.assoc, h]

/-- The finite-level comparison commutes with the pullback along a scheme morphism followed
by any coefficient map from the pulled-back level. -/
theorem integralLevelCohomologyMap_pullback {X Y : SeparatedFiniteType Ω}
    (g : Y.base ⟶ X.base) (q : ℕ) {M : ModuleSheaf X.base.left 𝒪} {N : ModuleSheaf Y.base.left 𝒪}
    (b : (inverseImage g.left 𝒪).obj M ⟶ N) :
    (stageLift P).map ((cohomologyPullback g.left 𝒪 q).app M ≫ (cohomology Y.base.left 𝒪 q).map b) ≫
        (integralLevelCohomologyMap P Y q).app N =
      (integralLevelCohomologyMap P X q).app M ≫
        integralPushforwardPullback P g (integralLevelPullback P g.left b) q := by
  let S := DerivedCategory.singleFunctor
    (Mod (AbSh Y.base.left) (integralRing P Y.base.left)) 0
  let a := integralLevelInverseImageHom P g.left M
  let c := S.map ((integralLevel P Y.base.left).map b)
  have hb : integralLevelPullback P g.left b = a ≫ c := by
    simp only [integralLevelPullback, integralLevelInverseImageHom, a, c, Functor.map_comp, Category.assoc]
    rfl
  have h := integralPushforwardPullback_comp P g a c q
  have hn := (integralLevelCohomologyMap P Y q).naturality b
  change (stageLift P).map ((cohomology Y.base.left 𝒪 q).map b) ≫ _ =
    _ ≫ (integralPushforwardCohomology P Y q).map c at hn
  let l := (stageLift P).map ((cohomologyPullback g.left 𝒪 q).app M)
  let r := (stageLift P).map ((cohomology Y.base.left 𝒪 q).map b)
  let θ := (integralLevelCohomologyMap P X q).app M
  let θ' := (integralLevelCohomologyMap P Y q).app N
  have hl := congrArg (· ≫ θ')
    ((stageLift P).map_comp ((cohomologyPullback g.left 𝒪 q).app M) ((cohomology Y.base.left 𝒪 q).map b))
  have hr := congrArg (θ ≫ ·)
    ((congrArg (fun t ↦ integralPushforwardPullback P g t q) hb).trans h)
  have hr' := hr.trans (Category.assoc _ _ _).symm
  have hl' := integralLevelCohomologyMap_upperStar P g q M
  exact coefficient_square l r θ' _ _ _ hl hn hl' hr'

end Langlands.Geometry.LambdaAdicRealization
