import Langlands.Geometry.LambdaAdicWeilModuleSections
import Langlands.Geometry.LambdaAdicWeilPointCohomology

noncomputable section

namespace Langlands.Geometry.LambdaAdicWeilSheaf

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open _root_.AlgebraicGeometry.ProEtale _root_.AlgebraicGeometry.ProEtale.CondensedRing

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

private def isoOfPrecomposeEquivalence {A B C : Type*} [Category A] [Category B] [Category C]
    (e : A ≌ B) {F G : B ⥤ C} (i : e.functor ⋙ F ≅ e.functor ⋙ G) : F ≅ G :=
  (e.congrLeft (E := C)).fullyFaithfulInverse.preimageIso i

private theorem isoOfPrecomposeEquivalence_hom_app {A B C : Type*}
    [Category A] [Category B] [Category C]
    (e : A ≌ B) {F G : B ⥤ C} (i : e.functor ⋙ F ≅ e.functor ⋙ G) (M : A) :
    (isoOfPrecomposeEquivalence e i).hom.app (e.functor.obj M) = i.hom.app M :=
  NatTrans.congr_app ((e.congrLeft (E := C)).fullyFaithfulInverse.map_preimage i.hom) M

private theorem natTrans_ext_precomposeEquivalence {A B C : Type*}
    [Category A] [Category B] [Category C] (e : A ≌ B) {F G : B ⥤ C} {α β : F ⟶ G}
    (h : ∀ M, α.app (e.functor.obj M) = β.app (e.functor.obj M)) : α = β :=
  (e.congrLeft (E := C)).fullyFaithfulInverse.map_injective (NatTrans.ext (funext h))

section LinearSections

variable (ℓ : ℕ) [Fact ℓ.Prime]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "E" => adicSheafEquivCondensedMod ℓ
local notation "Γₐ" => adicGlobalSections ℓ
local notation "Γₘ" => moduleSections Λ
private abbrev forgetLinearSections : WeilCoefficients.{u} ℓ ⥤ Ab.{u + 1} :=
  forget₂ _ _

local notation "U" => forgetLinearSections ℓ

private abbrev ModuleSheaf (X : Scheme.{u}) :=
  Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X)

/-- Linear sections of a condensed module, using the adic-sheaf model for the scalar action. -/
abbrev linearSections (X : Scheme.{u}) : ModuleSheaf ℓ X ⥤ WeilCoefficients.{u} ℓ :=
  (E X).inverse ⋙ Γₐ X

local notation "V" => linearSections ℓ

instance linearSections_additive (X : Scheme.{u}) : (V X).Additive := by
  have : (E X).inverse.Additive := Functor.additive_of_preserves_binary_products _
  unfold linearSections
  infer_instance

private def adicCompLinearSectionsLowerStarIso {X Y : Scheme.{u}} (p : X ⟶ Y) :
    (E X).functor ⋙ lowerStar Λ p ⋙ V Y ≅ (E X).functor ⋙ V X :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (adicLowerStarCompCondensedModIso ℓ p).symm (V Y) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (adicLowerStar ℓ p) ((E Y).funInvIdAssoc (Γₐ Y)) ≪≫
    adicLowerStarCompGlobalSectionsIso ℓ p ≪≫ ((E X).funInvIdAssoc (Γₐ X)).symm

/-- Linear sections of a direct image agree with linear sections on the source. -/
def linearSectionsLowerStarIso {X Y : Scheme.{u}} (p : X ⟶ Y) :
    lowerStar Λ p ⋙ V Y ≅ V X :=
  isoOfPrecomposeEquivalence (E X) (adicCompLinearSectionsLowerStarIso ℓ p)

theorem linearSectionsLowerStarIso_hom_app_adic {X Y : Scheme.{u}} (p : X ⟶ Y)
    (M : AdicSheaf ℓ X) :
    (linearSectionsLowerStarIso ℓ p).hom.app ((E X).functor.obj M) =
      (V Y).map ((adicLowerStarCompCondensedModIso ℓ p).inv.app M) ≫
        ((E Y).funInvIdAssoc (Γₐ Y)).hom.app ((adicLowerStar ℓ p).obj M) ≫
        (adicLowerStarCompGlobalSectionsIso ℓ p).hom.app M ≫
        ((E X).funInvIdAssoc (Γₐ X)).inv.app M := by
  rw [linearSectionsLowerStarIso, isoOfPrecomposeEquivalence_hom_app]
  simp only [adicCompLinearSectionsLowerStarIso, Iso.trans_hom, Iso.symm_hom,
    NatTrans.comp_app, Functor.associator_inv_app, Functor.associator_hom_app,
    Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, Category.id_comp]

private def adicCompLinearSectionsForgetIso (X : Scheme.{u}) :
    (E X).functor ⋙ V X ⋙ U ≅ (E X).functor ⋙ Γₘ X :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight ((E X).funInvIdAssoc (Γₐ X)) U ≪≫
    (condensedModGlobalSectionsIso ℓ X).symm

/-- Forgetting the scalar action identifies linear sections with abelian sections. -/
def linearSectionsForgetIso (X : Scheme.{u}) : V X ⋙ U ≅ Γₘ X :=
  isoOfPrecomposeEquivalence (E X) (adicCompLinearSectionsForgetIso ℓ X)

theorem linearSectionsForgetIso_hom_app_adic {X : Scheme.{u}} (M : AdicSheaf ℓ X) :
    (linearSectionsForgetIso ℓ X).hom.app ((E X).functor.obj M) =
      (U).map (((E X).funInvIdAssoc (Γₐ X)).hom.app M) ≫
        (condensedModGlobalSectionsIso ℓ X).inv.app M := by
  rw [linearSectionsForgetIso, isoOfPrecomposeEquivalence_hom_app]
  simp only [adicCompLinearSectionsForgetIso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Functor.associator_inv_app, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
    Category.id_comp]

private theorem globalSectionsForgetAbIso_hom_app {X : Scheme.{u}}
    (G : Sheaf (Scheme.ProEt.topology X) (WeilCoefficients.{u} ℓ)) :
    (globalSectionsForgetAbIso ℓ X).hom.app G =
      (U).map ((Sheaf.ΓNatIsoSheafSections _ _ (Scheme.ProEt.isTerminalMkId X)).hom.app G) ≫
        (Sheaf.ΓNatIsoSheafSections _ _ (Scheme.ProEt.isTerminalMkId X)).inv.app
          ((weilCoefficientsForgetAb ℓ X).obj G) := by
  simp only [globalSectionsForgetAbIso, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
    NatTrans.comp_app, NatTrans.id_app, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
    Functor.whiskerLeft_app, Functor.whiskerRight_app]
  erw [Category.id_comp]

private theorem globalSectionsForgetAbIso_lowerStar {X Y : Scheme.{u}} (p : X ⟶ Y)
    (G : Sheaf (Scheme.ProEt.topology X) (WeilCoefficients.{u} ℓ)) :
    (U).map ((globalSectionsLowerStarIso (WeilCoefficients.{u} ℓ) p).hom.app G) ≫
        (globalSectionsForgetAbIso ℓ X).hom.app G =
      (globalSectionsForgetAbIso ℓ Y).hom.app
          ((ProEtale.lowerStar (WeilCoefficients.{u} ℓ) p).obj G) ≫
        (globalSectionsLowerStarIso Ab.{u + 1} p).hom.app
          ((weilCoefficientsForgetAb ℓ X).obj G) := by
  rw [globalSectionsLowerStarIso_hom_app', globalSectionsLowerStarIso_hom_app',
    globalSectionsForgetAbIso_hom_app, globalSectionsForgetAbIso_hom_app]
  simp only [Functor.map_comp, Category.assoc]
  let e := Sheaf.ΓNatIsoSheafSections (Scheme.ProEt.topology X) (WeilCoefficients.{u} ℓ)
    (Scheme.ProEt.isTerminalMkId X)
  rw [← (U).map_comp_assoc (e.inv.app G) (e.hom.app G), Iso.inv_hom_id_app,
    (U).map_id, Category.id_comp]
  erw [Iso.inv_hom_id_app_assoc]
  rfl

private theorem condensedModGlobalSectionsIso_lowerStar {X Y : Scheme.{u}} (p : X ⟶ Y)
    (M : AdicSheaf ℓ X) :
    (U).map ((adicLowerStarCompGlobalSectionsIso ℓ p).hom.app M) ≫
      (condensedModGlobalSectionsIso ℓ X).inv.app M =
    (condensedModGlobalSectionsIso ℓ Y).inv.app ((adicLowerStar ℓ p).obj M) ≫
      (Γₘ Y).map ((adicLowerStarCompCondensedModIso ℓ p).hom.app M) ≫
      (moduleSectionsLowerStarIso Λ p).hom.app ((E X).functor.obj M) := by
  have h (Z : Scheme.{u}) (N : AdicSheaf ℓ Z) :
      (condensedModGlobalSectionsIso ℓ Z).inv.app N =
        (globalSectionsForgetAbIso ℓ Z).hom.app N.X := by
    simp only [condensedModGlobalSectionsIso, Iso.trans_inv, NatTrans.comp_app,
      Iso.symm_inv, Iso.refl_inv, Functor.associator_hom_app,
      Functor.isoWhiskerLeft_inv, Functor.whiskerLeft_app,
      Category.id_comp, Category.comp_id]
    rfl
  rw [h, h]
  change (U).map ((globalSectionsLowerStarIso (WeilCoefficients.{u} ℓ) p).hom.app M.X) ≫
      (globalSectionsForgetAbIso ℓ X).hom.app M.X =
    (globalSectionsForgetAbIso ℓ Y).hom.app
        ((ProEtale.lowerStar (WeilCoefficients.{u} ℓ) p).obj M.X) ≫
      (Sheaf.Γ (Scheme.ProEt.topology Y) Ab.{u + 1}).map
        ((adicLowerStarCompCondensedModIso ℓ p).hom.app M).hom ≫
      (globalSectionsLowerStarIso Ab.{u + 1} p).hom.app ((weilCoefficientsForgetAb ℓ X).obj M.X)
  erw [adicLowerStarCompCondensedModIso_hom_app_hom,
    (Sheaf.Γ (Scheme.ProEt.topology Y) Ab.{u + 1}).map_id, Category.id_comp]
  exact globalSectionsForgetAbIso_lowerStar ℓ p M.X

/-- The direct-image comparison commutes with forgetting scalars from linear sections. -/
theorem linearSectionsForgetIso_lowerStar {X Y : Scheme.{u}} (p : X ⟶ Y)
    (M : ModuleSheaf ℓ X) :
    (U).map ((linearSectionsLowerStarIso ℓ p).hom.app M) ≫
        (linearSectionsForgetIso ℓ X).hom.app M =
      (linearSectionsForgetIso ℓ Y).hom.app ((lowerStar Λ p).obj M) ≫
        (moduleSectionsLowerStarIso Λ p).hom.app M := by
  have h : (Functor.associator (lowerStar Λ p) (V Y) (U)).inv ≫
      Functor.whiskerRight (linearSectionsLowerStarIso ℓ p).hom (U) ≫
      (linearSectionsForgetIso ℓ X).hom =
    Functor.whiskerLeft (lowerStar Λ p) (linearSectionsForgetIso ℓ Y).hom ≫
      (moduleSectionsLowerStarIso Λ p).hom := by
    apply natTrans_ext_precomposeEquivalence (E X)
    intro N
    simp only [NatTrans.comp_app, Functor.associator_inv_app, Functor.whiskerRight_app,
      Functor.whiskerLeft_app, Category.id_comp]
    rw [linearSectionsLowerStarIso_hom_app_adic, linearSectionsForgetIso_hom_app_adic]
    simp only [Functor.map_comp, Category.assoc]
    let e := (E X).funInvIdAssoc (Γₐ X)
    rw [← (U).map_comp_assoc (e.inv.app N) (e.hom.app N), Iso.inv_hom_id_app,
      (U).map_id, Category.id_comp, condensedModGlobalSectionsIso_lowerStar,
      ← reassoc_of% linearSectionsForgetIso_hom_app_adic ℓ ((adicLowerStar ℓ p).obj N)]
    let τ := adicLowerStarCompCondensedModIso ℓ p
    have hn := (linearSectionsForgetIso ℓ Y).hom.naturality (τ.inv.app N)
    change (U).map ((V Y).map (τ.inv.app N)) ≫
        (linearSectionsForgetIso ℓ Y).hom.app ((E Y).functor.obj ((adicLowerStar ℓ p).obj N)) =
      (linearSectionsForgetIso ℓ Y).hom.app ((lowerStar Λ p).obj ((E X).functor.obj N)) ≫
        (Γₘ Y).map (τ.inv.app N) at hn
    erw [reassoc_of% hn, ← (Γₘ Y).map_comp_assoc, Iso.inv_hom_id_app, (Γₘ Y).map_id,
      Category.id_comp]
  simpa only [NatTrans.comp_app, Functor.associator_inv_app, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, Category.id_comp] using NatTrans.congr_app h M

private theorem inverse_square {A : Type*} [Category A] {W X Y Z : A}
    (i : W ≅ X) (j : Y ≅ Z) (f : W ⟶ Y) (g : X ⟶ Z)
    (h : i.hom ≫ g = f ≫ j.hom) : i.inv ≫ f = g ≫ j.inv := by
  rw [← cancel_mono j.hom, Category.assoc, Category.assoc, j.inv_hom_id, Category.comp_id,
    ← h, i.inv_hom_id_assoc]

private theorem linearSectionsForgetIso_lowerStar_inv {X Y : Scheme.{u}} (p : X ⟶ Y)
    (M : ModuleSheaf ℓ X) :
    (U).map ((linearSectionsLowerStarIso ℓ p).inv.app M) ≫
        (linearSectionsForgetIso ℓ Y).hom.app ((lowerStar Λ p).obj M) =
      (linearSectionsForgetIso ℓ X).hom.app M ≫
        (moduleSectionsLowerStarIso Λ p).inv.app M := by
  exact inverse_square ((U).mapIso ((linearSectionsLowerStarIso ℓ p).app M))
    ((moduleSectionsLowerStarIso Λ p).app M) _ _ (linearSectionsForgetIso_lowerStar ℓ p M)

/-- A restriction identity for abelian sections gives the corresponding identity on
linear sections after pullback of a direct image. -/
theorem linearSections_pointPullback {X Y S : Scheme.{u}} (f : Y ⟶ X)
    (p : X ⟶ S) (q : Y ⟶ S) (w : f ≫ p = q) (v : X ⟶ Y)
    (β : upperStar Λ f ≅ lowerStar Λ v) (M : ModuleSheaf ℓ X)
    (hr : (moduleSectionsToUpperStar Λ f).app M ≫ (Γₘ Y).map (β.hom.app M) =
      (moduleSectionsLowerStarIso Λ v).inv.app M) :
    (linearSectionsLowerStarIso ℓ p).inv.app M ≫
        (V S).map ((pointPullback ℓ f p q w).app M) ≫
        (linearSectionsLowerStarIso ℓ q).hom.app ((upperStar Λ f).obj M) ≫
        (V Y).map (β.hom.app M) =
      (linearSectionsLowerStarIso ℓ v).inv.app M := by
  apply (U).map_injective
  let eY := (linearSectionsForgetIso ℓ Y).app ((lowerStar Λ v).obj M)
  rw [← cancel_mono eY.hom]
  simp only [Functor.map_comp, Category.assoc]
  let e (Z : Scheme.{u}) := (linearSectionsForgetIso ℓ Z).hom
  let α := (pointPullback ℓ f p q w).app M
  let b := β.hom.app M
  have hb : (U).map ((V Y).map b) ≫ (e Y).app ((lowerStar Λ v).obj M) =
      (e Y).app ((upperStar Λ f).obj M) ≫ (Γₘ Y).map b :=
    (e Y).naturality b
  have ha :
      (U).map ((V S).map α) ≫ (e S).app ((lowerStar Λ q).obj ((upperStar Λ f).obj M)) =
        (e S).app ((lowerStar Λ p).obj M) ≫ (Γₘ S).map α :=
    (e S).naturality α
  erw [hb, reassoc_of% linearSectionsForgetIso_lowerStar ℓ q ((upperStar Λ f).obj M),
    reassoc_of% ha, reassoc_of% linearSectionsForgetIso_lowerStar_inv ℓ p M,
    linearSectionsForgetIso_lowerStar_inv,
    reassoc_of% moduleSections_pointPullback ℓ f p q w M, hr]

variable (k : Type u) [Field k] [IsSepClosed k]

local notation "s" => Spec (CommRingCat.of k)

/-- Linear sections at the geometric point are represented by the free rank-one module. -/
def linearSectionsIsoPointSections : V s ≅ pointSections ℓ k :=
  isoOfPrecomposeEquivalence (E s)
    ((E s).funInvIdAssoc (Γₐ s) ≪≫ (adicEquivCompPointSectionsIso ℓ k).symm)

instance linearSections_preservesFiniteLimits : PreservesFiniteLimits (V s) := by
  have : PreservesFiniteLimits (pointSections ℓ k) := inferInstance
  exact preservesFiniteLimits_of_natIso (linearSectionsIsoPointSections ℓ k).symm

instance linearSections_preservesFiniteColimits : PreservesFiniteColimits (V s) := by
  have : PreservesFiniteColimits (pointSections ℓ k) := inferInstance
  exact preservesFiniteColimits_of_natIso (linearSectionsIsoPointSections ℓ k).symm

end LinearSections

end Langlands.Geometry.LambdaAdicWeilSheaf
