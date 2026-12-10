import Langlands.Geometry.LambdaAdicWeilLinearSections
import Langlands.Geometry.LambdaAdicWeilDerivedSectionsComparison
import WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedFunctor.SingleFunctor

noncomputable section

namespace Langlands.Geometry.LambdaAdicWeilSheaf

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open _root_.AlgebraicGeometry.ProEtale _root_.AlgebraicGeometry.ProEtale.CondensedRing

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

variable (ℓ : ℕ) [Fact ℓ.Prime]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "V" => linearSections ℓ
local notation "Γₐ" => adicGlobalSections ℓ
local notation "E" => adicSheafEquivCondensedMod ℓ
local notation "f*" => CondensedRing.upperStar Λ
local notation "f_*" => CondensedRing.lowerStar Λ
local notation "D" => Functor.mapDerivedCategory
local notation "R" => Functor.rightDerivedFunctor

private theorem derivedCompIsoOfIso_single
    {C₁ C₂ A₁ A₂ : Type*} [Category C₁] [Category C₂] [Category A₁] [Category A₂]
    [Abelian C₁] [Abelian C₂] [Abelian A₁] [Abelian A₂]
    [HasDerivedCategory C₁] [HasDerivedCategory C₂] [HasDerivedCategory A₁]
    [HasDerivedCategory A₂]
    {F : C₁ ⥤ C₂} {G : C₂ ⥤ A₂} {J : C₁ ⥤ A₁} {K : A₁ ⥤ A₂}
    [F.Additive] [G.Additive] [J.Additive] [K.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteLimits G]
    [PreservesFiniteLimits J] [PreservesFiniteLimits K]
    [PreservesFiniteColimits F] [PreservesFiniteColimits G]
    [PreservesFiniteColimits J] [PreservesFiniteColimits K] (e : F ⋙ G ≅ J ⋙ K) (M : C₁) :
    (Functor.mapDerivedCategoryCompIsoOfIso e).hom.app
        ((DerivedCategory.singleFunctor C₁ 0).obj M) ≫
      (D K).map ((J.mapDerivedCategorySingleFunctor 0).hom.app M) ≫
      (K.mapDerivedCategorySingleFunctor 0).hom.app (J.obj M) ≫
      (DerivedCategory.singleFunctor A₂ 0).map (e.inv.app M) =
    (D G).map ((F.mapDerivedCategorySingleFunctor 0).hom.app M) ≫
      (G.mapDerivedCategorySingleFunctor 0).hom.app (F.obj M) := by
  have h := Functor.mapDerivedCategoryNatIso_comp_hom_app_singleFunctor J K (F ⋙ G) e M
  rw [← Functor.mapDerivedCategoryCompIso_hom_app_singleFunctor F G] at h
  simp only [Functor.mapDerivedCategoryCompIsoOfIso, Iso.trans_hom, Iso.symm_hom,
    NatTrans.comp_app, Category.assoc]
  rw [reassoc_of% h, Iso.hom_inv_id_app_assoc, ← Functor.map_comp, Iso.hom_inv_id_app]
  erw [(DerivedCategory.singleFunctor A₂ 0).map_id ((F ⋙ G).obj M), Category.comp_id]

private abbrev ModuleSheaf (X : Scheme.{u}) :=
  Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X)

local instance moduleSheafHasDerived (X : Scheme.{u}) :
    HasDerivedCategory.{u + 1} (ModuleSheaf ℓ X) :=
  HasDerivedCategory.ofIsGrothendieckAbelian _

local instance lowerStarIsEquivalence {X Y : Scheme.{u}} (p : X ⟶ Y) [IsIso p] :
    (f_* p).IsEquivalence :=
  (lowerStarEquivalenceOfIso Λ (asIso p)).isEquivalence_functor

section Point

variable (k : Type u) [Field k] [IsSepClosed k]

local notation "s" => Spec (CommRingCat.of k)

/-- The exact sections functor on the geometric point applied to complexes. -/
abbrev derivedLinearSectionsAtPoint := D (V s)

/-- On the separably closed point the graded morphism functor is cohomology of derived
linear sections, with its coefficient-module structure. -/
def gradedHomIsoLinearSections [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)] (i : ℤ) :
    gradedHom ℓ k (-i) ≅ derivedLinearSectionsAtPoint ℓ k ⋙
      DerivedCategory.homologyFunctor (WeilCoefficients.{u} ℓ) i ⋙
        WeilCoefficients.toModuleCat ℓ :=
  gradedHomIsoPointSections ℓ k i ≪≫
    Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight (linearSectionsIsoPointSections ℓ k).symm _) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight ((V s).mapDerivedCategoryHomologyFunctorIso i) _ ≪≫
    Functor.associator _ _ _

/-- Derived linear sections factor through ordinary derived pushforward to the geometric point. -/
def linearDerivedSectionsIsoPoint {X : Scheme.{u}} (p : X ⟶ s) :
    R (V X) ≅ R (f_* p) ⋙ D (V s) :=
  rightDerivedSectionsOverExact (linearSectionsLowerStarIso ℓ p)

/-- When pullback is identified with direct image along a scheme isomorphism, the section
identity for that pullback determines its action on total derived sections. -/
theorem linearDerivedSections_pointPullback {X Y : Scheme.{u}} (f : Y ⟶ X)
    (p : X ⟶ s) (q : Y ⟶ s) (w : f ≫ p = q) (v : X ⟶ Y) [IsIso v]
    (β : f* f ≅ f_* v)
    (hr : ∀ M,
      (moduleSectionsToUpperStar Λ f).app M ≫ (moduleSections Λ Y).map (β.hom.app M) =
        (moduleSectionsLowerStarIso Λ v).inv.app M)
    (K : DerivedCategory (ModuleSheaf ℓ X)) :
    (linearDerivedSectionsIsoPoint ℓ k p).hom.app K ≫
        (D (V s)).map ((derivedPointPullback ℓ f p q w).app K) ≫
        (linearDerivedSectionsIsoPoint ℓ k q).inv.app
          ((f* f).leftDerivedFunctor.obj K) ≫
        (R (V Y)).map ((leftDerivedUpperStarIsoMapDerivedCategory Λ f).hom.app K ≫
          (Functor.mapDerivedCategoryNatIso β).hom.app K) =
      (Functor.rightDerivedFunctorIsoMapDerivedCategoryComp
        (linearSectionsLowerStarIso ℓ v)).hom.app K := by
  let e := leftDerivedUpperStarIsoMapDerivedCategory Λ f
  let γ := linearDerivedSectionsIsoPoint ℓ k q
  have h := rightDerivedSectionsOverExact_pullback (pointPullback ℓ f p q w) β
    (linearSectionsLowerStarIso ℓ p) (linearSectionsLowerStarIso ℓ q)
    (linearSectionsLowerStarIso ℓ v) (fun M ↦ linearSections_pointPullback ℓ f p q w v β M (hr M)) K
  rw [derivedPointPullback_eq_rightDerivedPullback]
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.map_comp, Category.assoc]
  have hn := γ.inv.naturality (e.inv.app K)
  change (D (V s)).map ((R (f_* q)).map (e.inv.app K)) ≫
      γ.inv.app ((f* f).leftDerivedFunctor.obj K) =
    γ.inv.app ((D (f* f)).obj K) ≫ (R (V Y)).map (e.inv.app K) at hn
  erw [reassoc_of% hn, ← (R (V Y)).map_comp_assoc, Iso.inv_hom_id_app, (R (V Y)).map_id,
    Category.id_comp]
  exact h

end Point

/-- Derived adic sections identify with derived linear sections under the equivalence of
adic sheaves and condensed modules. -/
def adicDerivedSectionsIsoLinear (X : Scheme.{u}) :
    R (Γₐ X) ≅ D ((E X).functor) ⋙ R (V X) :=
  Functor.rightDerivedFunctorIsoMapDerivedCategoryComp ((E X).funInvIdAssoc (Γₐ X))

/-- Derived sections commute with direct image along an isomorphism, compatibly with the
equivalence of the two models of adic sheaves. -/
theorem adicDerivedSectionsIsoLinear_transport {X Y : Scheme.{u}} (v : X ⟶ Y) [IsIso v]
    (K : DerivedCategory (AdicSheaf ℓ X)) :
    (adicDerivedSectionsIsoLinear ℓ X).hom.app K ≫
      (Functor.rightDerivedFunctorIsoMapDerivedCategoryComp
        (linearSectionsLowerStarIso ℓ v)).hom.app ((D ((E X).functor)).obj K) =
    (Functor.rightDerivedFunctorIsoMapDerivedCategoryComp
      (adicLowerStarCompGlobalSectionsIso ℓ v)).hom.app K ≫
      (adicDerivedSectionsIsoLinear ℓ Y).hom.app ((D (adicLowerStar ℓ v)).obj K) ≫
      (R (V Y)).map ((Functor.mapDerivedCategoryCompIsoOfIso
        (adicLowerStarCompCondensedModIso ℓ v)).hom.app K) := by
  let c := adicLowerStarCompCondensedModIso ℓ v
  let eX := (E X).funInvIdAssoc (Γₐ X)
  let eY := (E Y).funInvIdAssoc (Γₐ Y)
  let γ₀ := adicLowerStarCompGlobalSectionsIso ℓ v
  let γ₁ := linearSectionsLowerStarIso ℓ v
  let γ := Functor.associator (E X).functor (f_* v) (V Y) ≪≫
    Functor.isoWhiskerLeft (E X).functor γ₁ ≪≫ eX
  have h₁ := Functor.rightDerivedFunctorIsoMapDerivedCategoryComp_hom_app_comp eX γ₁ γ
    (Iso.refl ((E X).functor ⋙ f_* v)) (fun M ↦ by
      simp [γ, Functor.isoWhiskerLeft_hom]) K
  have h₂ := Functor.rightDerivedFunctorIsoMapDerivedCategoryComp_hom_app_comp γ₀ eY γ c
    (fun M ↦ by
      simp only [γ, Iso.trans_hom, NatTrans.comp_app, Functor.associator_hom_app,
        Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, Category.id_comp]
      rw [linearSectionsLowerStarIso_hom_app_adic]
      simp only [Category.assoc]
      erw [Iso.inv_hom_id_app, Category.comp_id]) K
  simp only [Functor.mapDerivedCategoryNatIso_refl, Iso.refl_symm, NatTrans.id_app,
    Category.id_comp] at h₁
  unfold adicDerivedSectionsIsoLinear
  rw [h₁]
  erw [reassoc_of% h₂]
  simp only [Functor.mapDerivedCategoryCompIsoOfIso, Iso.trans_hom, Iso.symm_hom,
    NatTrans.comp_app, ← (R (V Y)).map_comp, Category.assoc]
  rw [Functor.mapDerivedCategoryNatIso_symm, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app_assoc]

/-- The degree-zero inclusion identifies adic and linear derived sections of a sheaf. -/
def adicSectionsSingleIsoLinear (X : Scheme.{u}) :
    DerivedCategory.singleFunctor (AdicSheaf ℓ X) 0 ⋙ R (Γₐ X) ≅
      ((E X).functor ⋙ DerivedCategory.singleFunctor (ModuleSheaf ℓ X) 0) ⋙ R (V X) :=
  Functor.isoWhiskerLeft _ (adicDerivedSectionsIsoLinear ℓ X) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight ((E X).functor.mapDerivedCategorySingleFunctor 0) _

/-- In degree zero, the direct-image transport is carried to the corresponding linear
transport followed by the comparison of the two models of direct image. -/
theorem adicSectionsSingleIsoLinear_transport {X Y : Scheme.{u}} (e : X ≅ Y)
    (M : AdicSheaf ℓ X) :
    (adicSectionsSingleIsoLinear ℓ X).hom.app M ≫
      (Functor.rightDerivedFunctorIsoMapDerivedCategoryComp
        (linearSectionsLowerStarIso ℓ e.hom)).hom.app
          ((DerivedCategory.singleFunctor (ModuleSheaf ℓ X) 0).obj ((E X).functor.obj M)) ≫
      (R (V Y)).map (((f_* e.hom).mapDerivedCategorySingleFunctor 0).hom.app
          ((E X).functor.obj M) ≫
        (DerivedCategory.singleFunctor (ModuleSheaf ℓ Y) 0).map
          ((adicLowerStarCompCondensedModIso ℓ e.hom).inv.app M)) =
    (adicSectionsTransport ℓ e M).hom ≫
      (adicSectionsSingleIsoLinear ℓ Y).hom.app ((adicLowerStar ℓ e.hom).obj M) := by
  let F := adicLowerStar ℓ e.hom
  let K := f_* e.hom
  let c := adicLowerStarCompCondensedModIso ℓ e.hom
  let δ := Functor.rightDerivedFunctorIsoMapDerivedCategoryComp
    (linearSectionsLowerStarIso ℓ e.hom)
  let sX := (E X).functor.mapDerivedCategorySingleFunctor 0
  let tY := adicDerivedSectionsIsoLinear ℓ Y
  have hn := δ.hom.naturality (sX.hom.app M)
  change (R (V X)).map (sX.hom.app M) ≫ δ.hom.app _ =
    δ.hom.app _ ≫ (R (V Y)).map ((D K).map (sX.hom.app M)) at hn
  have hny := tY.hom.naturality ((F.mapDerivedCategorySingleFunctor 0).hom.app M)
  change (R (Γₐ Y)).map _ ≫ tY.hom.app _ =
    tY.hom.app _ ≫ (R (V Y)).map ((D ((E Y).functor)).map _) at hny
  have hs := congrArg (fun z ↦ (R (V Y)).map z) (derivedCompIsoOfIso_single c M)
  simp only [adicSectionsSingleIsoLinear, adicSectionsTransport, Iso.trans_hom,
    NatTrans.comp_app, Iso.app_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.associator_inv_app,
    Functor.mapIso_hom, Category.id_comp, Category.assoc]
  erw [reassoc_of% hn, reassoc_of% adicDerivedSectionsIsoLinear_transport ℓ e.hom,
    reassoc_of% hny]
  simp only [Functor.map_comp] at hs ⊢
  erw [hs]

private abbrev single₀ (C : Type*) [Category C] [Abelian C] [HasDerivedCategory C] :=
  DerivedCategory.singleFunctor C 0

/-- Derived inverse image of a module in degree zero agrees with its ordinary inverse image
in degree zero. -/
def condensedPullbackSingleIso {X Y : Scheme.{u}} (f : Y ⟶ X) (M : ModuleSheaf ℓ X) :
    (f* f).leftDerivedFunctor.obj ((single₀ (ModuleSheaf ℓ X)).obj M) ≅
      (single₀ (ModuleSheaf ℓ Y)).obj ((f* f).obj M) :=
  (leftDerivedUpperStarIsoMapDerivedCategory Λ f).app _ ≪≫
    ((f* f).mapDerivedCategorySingleFunctor 0).app M

section SinglePoint

variable (k : Type u) [Field k] [IsSepClosed k]

local notation "s" => Spec (CommRingCat.of k)
local notation "P" => derivedLinearSectionsAtPoint ℓ k
local notation "Sₐ" => fun X ↦ single₀ (AdicSheaf ℓ X)
local notation "Sₘ" => fun X ↦ single₀ (ModuleSheaf ℓ X)

private abbrev adicDerivedSectionsFromSheaf (X : Scheme.{u}) :
    AdicSheaf ℓ X ⥤ DerivedCategory (WeilCoefficients.{u} ℓ) :=
  Sₐ X ⋙ R (Γₐ X)

/-- Adic derived sections of a sheaf in degree zero agree with the exact linear sections
of the ordinary pushforward of its condensed carrier to the geometric point. -/
def adicSectionsSingleIsoPoint {X : Scheme.{u}} (p : X ⟶ s) :
    adicDerivedSectionsFromSheaf ℓ X ≅ ((E X).functor ⋙ Sₘ X) ⋙ R (f_* p) ⋙ P :=
  adicSectionsSingleIsoLinear ℓ X ≪≫
    Functor.isoWhiskerLeft _ (linearDerivedSectionsIsoPoint ℓ k p)

private theorem linearDerivedSections_pointPullback_single {X Y : Scheme.{u}} (f : Y ⟶ X)
    (p : X ⟶ s) (q : Y ⟶ s) (w : f ≫ p = q) (v : X ⟶ Y) [IsIso v]
    (β : f* f ≅ f_* v)
    (hr : ∀ M,
      (moduleSectionsToUpperStar Λ f).app M ≫ (moduleSections Λ Y).map (β.hom.app M) =
        (moduleSectionsLowerStarIso Λ v).inv.app M)
    (M : ModuleSheaf ℓ X) :
    (linearDerivedSectionsIsoPoint ℓ k p).hom.app ((Sₘ X).obj M) ≫
        (P).map ((derivedPointPullback ℓ f p q w).app ((Sₘ X).obj M)) ≫
        (linearDerivedSectionsIsoPoint ℓ k q).inv.app
          ((f* f).leftDerivedFunctor.obj ((Sₘ X).obj M)) ≫
        (R (V Y)).map ((condensedPullbackSingleIso ℓ f M).hom ≫ (Sₘ Y).map (β.hom.app M)) =
      (Functor.rightDerivedFunctorIsoMapDerivedCategoryComp
        (linearSectionsLowerStarIso ℓ v)).hom.app ((Sₘ X).obj M) ≫
        (R (V Y)).map (((f_* v).mapDerivedCategorySingleFunctor 0).hom.app M) := by
  have h := linearDerivedSections_pointPullback ℓ k f p q w v β hr ((Sₘ X).obj M)
  have hs := Functor.mapDerivedCategoryNatIso_hom_app_singleFunctor β M
  simp only [condensedPullbackSingleIso, Iso.trans_hom, Iso.app_hom, Category.assoc]
  erw [← hs]
  simp only [Functor.map_comp] at h ⊢
  erw [reassoc_of% h]

/-- After comparison with the condensed carrier, ordinary pullback followed by a sheaf map
from the inverse direct image acts on adic sections by direct-image transport followed by
the same sheaf map. -/
theorem adicSectionsSingleIsoPoint_pullback {X Y : Scheme.{u}} (f : Y ⟶ X)
    (p : X ⟶ s) (q : Y ⟶ s) (w : f ≫ p = q) (e : Y ≅ X)
    (β : f* f ≅ f_* e.inv)
    (hr : ∀ M,
      (moduleSectionsToUpperStar Λ f).app M ≫ (moduleSections Λ Y).map (β.hom.app M) =
        (moduleSectionsLowerStarIso Λ e.inv).inv.app M)
    (M : AdicSheaf ℓ X) (N : AdicSheaf ℓ Y) (η : (adicLowerStar ℓ e.inv).obj M ⟶ N) :
    (adicSectionsSingleIsoPoint ℓ k p).hom.app M ≫
      (P).map ((derivedPointPullback ℓ f p q w).app ((Sₘ X).obj ((E X).functor.obj M)) ≫
        (R (f_* q)).map ((condensedPullbackSingleIso ℓ f ((E X).functor.obj M)).hom ≫
          (Sₘ Y).map (β.hom.app ((E X).functor.obj M) ≫
            (adicLowerStarCompCondensedModIso ℓ e.inv).inv.app M ≫ (E Y).functor.map η))) =
    (adicSectionsTransport ℓ e.symm M).hom ≫ (adicDerivedSectionsFromSheaf ℓ Y).map η ≫
      (adicSectionsSingleIsoPoint ℓ k q).hom.app N := by
  let c := adicLowerStarCompCondensedModIso ℓ e.inv
  let L := (E X).functor.obj M
  let ρ := linearDerivedSectionsIsoPoint ℓ k q
  let τ := adicSectionsSingleIsoLinear ℓ Y
  let μ := (condensedPullbackSingleIso ℓ f L).hom ≫
      (Sₘ Y).map (β.hom.app L ≫ c.inv.app M ≫ (E Y).functor.map η)
  have hn := ρ.inv.naturality μ
  change (P).map ((R (f_* q)).map μ) ≫ ρ.inv.app ((Sₘ Y).obj ((E Y).functor.obj N)) =
    ρ.inv.app _ ≫ (R (V Y)).map μ at hn
  have hη := τ.hom.naturality η
  change (adicDerivedSectionsFromSheaf ℓ Y).map η ≫ τ.hom.app N =
    τ.hom.app _ ≫ (R (V Y)).map ((Sₘ Y).map ((E Y).functor.map η)) at hη
  have h := linearDerivedSections_pointPullback_single ℓ k f p q w e.inv β hr L
  have ht := adicSectionsSingleIsoLinear_transport ℓ e.symm M
  apply (Iso.cancel_iso_inv_right _ _ (ρ.app ((Sₘ Y).obj ((E Y).functor.obj N)))).mp
  simp only [adicSectionsSingleIsoPoint, Iso.trans_hom, NatTrans.comp_app,
    Iso.app_inv, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, (P).map_comp, Category.assoc]
  erw [hn, Iso.hom_inv_id_app, Category.comp_id, hη]
  dsimp only [μ]
  simp only [Functor.map_comp] at h ht ⊢
  erw [reassoc_of% h, reassoc_of% ht]
  rfl

/-- The pullback comparison with the coefficient morphism expressed as a composite of
isomorphisms before taking its degree-zero image. -/
theorem adicSectionsSingleIsoPoint_pullback_of_iso {X Y : Scheme.{u}} (f : Y ⟶ X)
    (p : X ⟶ s) (q : Y ⟶ s) (w : f ≫ p = q) (e : Y ≅ X)
    {G : ModuleSheaf ℓ X ⥤ ModuleSheaf ℓ Y} (α : f* f ≅ G) (β : G ≅ f_* e.inv)
    (hr : ∀ M,
      (moduleSectionsToUpperStar Λ f).app M ≫
        (moduleSections Λ Y).map ((α ≪≫ β).hom.app M) =
        (moduleSectionsLowerStarIso Λ e.inv).inv.app M)
    (M : AdicSheaf ℓ X) (N : AdicSheaf ℓ Y) (η : (adicLowerStar ℓ e.inv).obj M ≅ N)
    (σ : (f* f).obj ((E X).functor.obj M) ≅ (E Y).functor.obj N)
    (hσ : σ = α.app ((E X).functor.obj M) ≪≫ β.app ((E X).functor.obj M) ≪≫
      (adicLowerStarCompCondensedModIso ℓ e.inv).symm.app M ≪≫ (E Y).functor.mapIso η) :
    (adicSectionsSingleIsoPoint ℓ k p).hom.app M ≫
      (P).map ((derivedPointPullback ℓ f p q w).app ((Sₘ X).obj ((E X).functor.obj M)) ≫
        (R (f_* q)).map ((condensedPullbackSingleIso ℓ f ((E X).functor.obj M)).hom ≫
          (Sₘ Y).map σ.hom)) =
    (adicSectionsTransport ℓ e.symm M).hom ≫ (adicDerivedSectionsFromSheaf ℓ Y).map η.hom ≫
      (adicSectionsSingleIsoPoint ℓ k q).hom.app N := by
  subst σ
  simpa only [Iso.trans_hom, Iso.app_hom, NatTrans.comp_app, Iso.symm_hom, Functor.mapIso_hom,
    Category.assoc] using adicSectionsSingleIsoPoint_pullback ℓ k f p q w e (α ≪≫ β) hr M N η.hom

end SinglePoint

end Langlands.Geometry.LambdaAdicWeilSheaf
