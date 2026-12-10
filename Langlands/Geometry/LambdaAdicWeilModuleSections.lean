import Langlands.Geometry.LambdaAdicWeilCompactPullback
import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.UpperLowerStar.Restriction
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.UpperLowerStar.AbsoluteFrobeniusNaturality
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.UpperLowerStar.SectionCounit
import WeilConjectures.WeilSheaf.CondensedModelBaseChangeCoherence

noncomputable section

namespace Langlands.Geometry.LambdaAdicWeilSheaf

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open _root_.AlgebraicGeometry.ProEtale _root_.AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj

universe u

set_option autoImplicit false
set_option maxHeartbeats 130000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

private theorem restrict_eq_mate {C A : Type*} [Category C] [Category A]
    {L R : C ⥤ C} (a : L ⊣ R) (G : C ⥤ A) (γ : R ⋙ G ≅ G) (κ : L ⟶ 𝟭 C)
    (M : C) :
    (G.map (a.unit.app M) ≫ γ.hom.app (L.obj M)) ≫ G.map (κ.app M) =
      G.map ((conjugateEquiv Adjunction.id a κ).app M) ≫ γ.hom.app M := by
  have h := unit_conjugateEquiv Adjunction.id a κ M
  change 𝟙 M ≫ (conjugateEquiv Adjunction.id a κ).app M =
    a.unit.app M ≫ R.map (κ.app M) at h
  rw [Category.id_comp] at h
  rw [Category.assoc, ← γ.hom.naturality, Functor.comp_map, ← G.map_comp_assoc, ← h]
  rfl

private def sectionsRestriction {C D A : Type*} [Category C] [Category D] [Category A]
    {L : C ⥤ D} {R : D ⥤ C} (a : L ⊣ R) {G : C ⥤ A} {J : D ⥤ A}
    (γ : R ⋙ G ≅ J) : G ⟶ L ⋙ J :=
  Functor.whiskerRight a.unit G ≫ Functor.whiskerLeft L γ.hom

private theorem restrict_eq_id_of_mate {C A : Type*} [Category C] [Category A]
    {L R : C ⥤ C} (a : L ⊣ R) {G : C ⥤ A} (γ : R ⋙ G ≅ G)
    (κ : L ⟶ 𝟭 C) (M : C)
    (h : G.map ((conjugateEquiv Adjunction.id a κ).app M) ≫ γ.hom.app M = 𝟙 _) :
    (sectionsRestriction a γ).app M ≫ G.map (κ.app M) = 𝟙 _ :=
  (restrict_eq_mate a G γ κ M).trans h

section Modules

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

private abbrev CondensedModules (X : Scheme.{u}) :=
  Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X)

local notation "Mₛ" => CondensedModules Λ
local notation "f*" => CondensedRing.upperStar Λ
local notation "f_*" => CondensedRing.lowerStar Λ
local notation "adj" => CondensedRing.upperStarLowerStarAdjunction Λ

/-- Abelian group valued sections of a condensed module on a scheme. -/
def moduleSections (X : Scheme.{u}) : Mₛ X ⥤ Ab.{u + 1} :=
  Mod.forget _ ⋙ Sheaf.Γ (Scheme.ProEt.topology X) Ab.{u + 1}

local notation "Γₘ" => moduleSections Λ

/-- Global sections of a direct image of modules agree with sections on its source. -/
def moduleSectionsLowerStarIso {X Y : Scheme.{u}} (p : X ⟶ Y) :
    f_* p ⋙ Γₘ Y ≅ Γₘ X := by
  unfold moduleSections
  exact Functor.isoWhiskerLeft (Mod.forget _) (globalSectionsLowerStarIso Ab.{u + 1} p)

local notation "γ" => moduleSectionsLowerStarIso Λ

omit [IsCommMonObj Λ] in
theorem moduleSectionsLowerStarIso_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (M : Mₛ X) :
    (Γₘ Z).map ((CondensedRing.lowerStarComp Λ f g).hom.app M) ≫
        (γ (f ≫ g)).hom.app M =
      (γ g).hom.app ((f_* f).obj M) ≫ (γ f).hom.app M := by
  change (Sheaf.Γ (Scheme.ProEt.topology Z) Ab.{u + 1}).map
      ((CondensedRing.lowerStarComp Λ f g).hom.app M).hom ≫
        (globalSectionsLowerStarIso Ab.{u + 1} (f ≫ g)).hom.app M.X =
      (globalSectionsLowerStarIso Ab.{u + 1} g).hom.app ((f_* f).obj M).X ≫
        (globalSectionsLowerStarIso Ab.{u + 1} f).hom.app M.X
  rw [CondensedRing.lowerStarComp_hom_app_hom]
  exact globalSectionsLowerStarIso_comp Ab.{u + 1} f g M.X

omit [IsCommMonObj Λ] in
theorem moduleSectionsLowerStarIso_congr {X Y : Scheme.{u}} {f g : X ⟶ Y}
    (h : f = g) (M : Mₛ X) :
    (Γₘ Y).map ((CondensedRing.lowerStarCongr Λ h).hom.app M) ≫ (γ g).hom.app M =
      (γ f).hom.app M := by
  subst g
  change (Γₘ Y).map (𝟙 _) ≫ _ = _
  simp

theorem moduleSectionsLowerStarIso_id (X : Scheme.{u}) (M : Mₛ X) :
    (γ (𝟙 X)).hom.app M = (Γₘ X).map ((CondensedRing.lowerStarId Λ X).hom.app M) := by
  change (globalSectionsLowerStarIso Ab.{u + 1} (𝟙 X)).hom.app M.X =
    (Sheaf.Γ (Scheme.ProEt.topology X) Ab.{u + 1}).map
      ((CondensedRing.lowerStarId Λ X).hom.app M).hom
  rw [CondensedRing.lowerStarId_hom_app_hom]
  exact globalSectionsLowerStarIso_id Ab.{u + 1} M.X

/-- Restriction of global sections of modules along a morphism of schemes. -/
def moduleSectionsToUpperStar {X Y : Scheme.{u}} (f : X ⟶ Y) :
    Γₘ Y ⟶ f* f ⋙ Γₘ X :=
  sectionsRestriction (adj f) (γ f)

local notation "ρ" => moduleSectionsToUpperStar Λ

theorem moduleSectionsToUpperStar_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (M : Mₛ Z) :
    (ρ (f ≫ g)).app M ≫
        (Γₘ X).map ((CondensedRing.upperStarComp Λ f g).hom.app M) =
      (ρ g).app M ≫ (ρ f).app ((f* g).obj M) := by
  simp only [moduleSectionsToUpperStar, sectionsRestriction, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, Category.assoc]
  rw [← (γ (f ≫ g)).hom.naturality]
  erw [← (Γₘ Z).map_comp_assoc, ← upperStarLowerStarAdjunction_unit_app_upperStarComp]
  simp only [Functor.map_comp, Category.assoc]
  let N := (f* f).obj ((f* g).obj M)
  let η := (adj f).unit.app ((f* g).obj M)
  change _ ≫ (Γₘ Z).map ((f_* g).map η) ≫
    (Γₘ Z).map ((CondensedRing.lowerStarComp Λ f g).hom.app N) ≫ (γ (f ≫ g)).hom.app N = _
  rw [moduleSectionsLowerStarIso_comp Λ f g N]
  have hn : (Γₘ Z).map ((f_* g).map η) ≫ (γ g).hom.app ((f_* f).obj N) =
      (γ g).hom.app ((f* g).obj M) ≫ (Γₘ Y).map η := (γ g).hom.naturality η
  rw [reassoc_of% hn]

theorem moduleSectionsToUpperStar_congr {X Y : Scheme.{u}} {f g : X ⟶ Y}
    (h : f = g) (M : Mₛ Y) :
    (ρ f).app M ≫ (Γₘ X).map ((CondensedRing.upperStarCongr Λ h).hom.app M) =
      (ρ g).app M := by
  subst g
  change _ ≫ (Γₘ X).map (𝟙 _) = _
  simp

theorem moduleSectionsToUpperStar_iso {X Y : Scheme.{u}} (e : X ≅ Y) (M : Mₛ Y) :
    (ρ e.hom).app M ≫ (Γₘ X).map ((CondensedRing.upperStarIsoLowerStarInv Λ e).hom.app M) =
      (γ e.inv).inv.app M := by
  have h := Adjunction.unit_leftAdjointUniq_hom_app (adj e.hom)
    (lowerStarEquivalenceOfIso Λ e).symm.toAdjunction M
  rw [lowerStarEquivalenceOfIso_symm_unit_app_eq, lowerStarEquivalenceOfIso_counitIso] at h
  have hc := moduleSectionsLowerStarIso_comp Λ e.inv e.hom M
  rw [← moduleSectionsLowerStarIso_congr Λ e.inv_hom_id, moduleSectionsLowerStarIso_id] at hc
  rw [← cancel_mono ((γ e.inv).hom.app M), Iso.inv_hom_id_app]
  simp only [moduleSectionsToUpperStar, sectionsRestriction, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, Category.assoc]
  rw [← (γ e.hom).hom.naturality_assoc]
  erw [← (Γₘ Y).map_comp_assoc,
    CondensedRing.upperStarIsoLowerStarInv, h, ← hc, ← Functor.map_comp, ← Functor.map_comp,
    ← Functor.map_comp]
  change (Γₘ Y).map
    ((CondensedRing.lowerStarComp Λ e.inv e.hom ≪≫ CondensedRing.lowerStarCongr Λ e.inv_hom_id ≪≫
      CondensedRing.lowerStarId Λ Y).inv.app M ≫
      (CondensedRing.lowerStarComp Λ e.inv e.hom ≪≫ CondensedRing.lowerStarCongr Λ e.inv_hom_id ≪≫
        CondensedRing.lowerStarId Λ Y).hom.app M) = 𝟙 _
  rw [Iso.inv_hom_id_app]
  exact (Γₘ Y).map_id M

private theorem globalSections_absFrobenius {X : Scheme.{u}} {p : ℕ} (hp : p.Prime)
    (hX : (p : Γ(X, ⊤)) = 0) (n : ℕ) (G : Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) :
    (Sheaf.Γ (Scheme.ProEt.topology X) Ab.{u + 1}).map
        ((ProEtale.lowerStarIterateFrobeniusIso Ab.{u + 1} hp hX n).inv.app G) ≫
      (globalSectionsLowerStarIso Ab.{u + 1} (X.iterateFrobenius hp hX n)).hom.app G = 𝟙 _ := by
  let T := Scheme.ProEt.mk (𝟙 X)
  let ε := Sheaf.ΓNatIsoSheafSections (Scheme.ProEt.topology X) Ab.{u + 1}
    (Scheme.ProEt.isTerminalMkId X)
  let κ := (ProEtale.lowerStarIterateFrobeniusIso Ab.{u + 1} hp hX n).inv.app G
  let t := overPullbackObjMkIdIso (X.iterateFrobenius hp hX n)
  have ht : (Scheme.ProEt.overPullbackIterateFrobeniusIso hp hX n).hom.app T = t.hom :=
    (Scheme.ProEt.isTerminalMkId X).hom_ext _ _
  have hκ : κ.hom.app (op T) = G.obj.map t.hom.op :=
    (lowerStarIterateFrobeniusIso_inv_app_hom_app hp hX n Ab.{u + 1} G (op T)).trans
      (congrArg (fun a ↦ G.obj.map a.op) ht)
  have hγ : (globalSectionsLowerStarIso Ab.{u + 1} (X.iterateFrobenius hp hX n)).hom.app G =
      ε.hom.app ((ProEtale.lowerStar Ab.{u + 1} (X.iterateFrobenius hp hX n)).obj G) ≫
        G.obj.map t.inv.op ≫ ε.inv.app G :=
    globalSectionsLowerStarIso_hom_app' Ab.{u + 1} (X.iterateFrobenius hp hX n) G
  have hn : (Sheaf.Γ (Scheme.ProEt.topology X) Ab.{u + 1}).map κ ≫
      ε.hom.app ((ProEtale.lowerStar Ab.{u + 1} (X.iterateFrobenius hp hX n)).obj G) =
        ε.hom.app G ≫ κ.hom.app (op T) :=
    ε.hom.naturality κ
  change (Sheaf.Γ (Scheme.ProEt.topology X) Ab.{u + 1}).map κ ≫ _ = 𝟙 _
  rw [hγ, ← Category.assoc, hn, hκ, Category.assoc, ← G.obj.map_comp_assoc, ← op_comp,
    t.inv_hom_id, op_id, G.obj.map_id, Category.id_comp]
  exact ε.hom_inv_id_app G

private theorem sections_map_comp_eq_id {D A : Type*} [Category D] [Category A]
    (J : D ⥤ A) {P Q : D} {m m' : P ⟶ Q} {d : J.obj Q ⟶ J.obj P}
    (h : m = m') (hd : J.map m' ≫ d = 𝟙 _) : J.map m ≫ d = 𝟙 _ :=
  h.symm ▸ hd

omit [IsCommMonObj Λ] in
private theorem moduleSections_absFrobenius_mate {X : Scheme.{u}} {p : ℕ} (hp : p.Prime)
    (hX : (p : Γ(X, ⊤)) = 0) (n : ℕ) (M : Mₛ X)
    (m : M ⟶ (f_* (X.iterateFrobenius hp hX n)).obj M)
    (hm : m.hom = (ProEtale.lowerStarIterateFrobeniusIso Ab.{u + 1} hp hX n).inv.app M.X) :
    (Γₘ X).map m ≫ (γ (X.iterateFrobenius hp hX n)).hom.app M = 𝟙 _ :=
  sections_map_comp_eq_id (Sheaf.Γ (Scheme.ProEt.topology X) Ab.{u + 1}) hm
    (globalSections_absFrobenius hp hX n M.X)

set_option maxHeartbeats 420000 in
/-- The absolute Frobenius restricts sections by the identity under its canonical
trivialization of inverse image. -/
theorem moduleSectionsToUpperStar_absFrobenius {X : Scheme.{u}} {p : ℕ} (hp : p.Prime)
    (hX : (p : Γ(X, ⊤)) = 0) (n : ℕ) (M : Mₛ X) :
    (ρ (X.iterateFrobenius hp hX n)).app M ≫
      (Γₘ X).map ((CondensedRing.upperStarIterateFrobeniusIso Λ hp hX n).hom.app M) =
        𝟙 _ :=
  restrict_eq_id_of_mate (adj (X.iterateFrobenius hp hX n)) (γ (X.iterateFrobenius hp hX n))
    (CondensedRing.upperStarIterateFrobeniusIso Λ hp hX n).hom M
    (moduleSections_absFrobenius_mate Λ hp hX n M
      ((conjugateEquiv Adjunction.id (adj (X.iterateFrobenius hp hX n))
        (CondensedRing.upperStarIterateFrobeniusIso Λ hp hX n).hom).app M)
      (conjugateEquiv_upperStarIterateFrobeniusIso_hom_app_hom Λ hp hX n M))

private def compWhiskerIdTransport {C D : Type*} [Category C] [Category D]
    {L : D ⥤ D} {F G H K : C ⥤ D} (α : F ≅ G) (β : G ≅ H ⋙ L) (κ : L ≅ 𝟭 D)
    (τ : H ≅ K) : F ≅ K :=
  (α ≪≫ β ≪≫ Functor.isoWhiskerLeft H κ ≪≫ Functor.rightUnitor H) ≪≫ τ

private theorem comp_whisker_id_transport_app {C D : Type*} [Category C] [Category D]
    {L : D ⥤ D} {F G H K : C ⥤ D} (α : F ≅ G) (β : G ≅ H ⋙ L) (κ : L ≅ 𝟭 D)
    (τ : H ≅ K) (M : C) :
    (compWhiskerIdTransport α β κ τ).hom.app M =
      α.hom.app M ≫ β.hom.app M ≫ κ.hom.app (H.obj M) ≫ τ.hom.app M := by
  simp [compWhiskerIdTransport]

private theorem sections_restriction_of_factors {C D A : Type*}
    [Category C] [Category D] [Category A] (J : D ⥤ A)
    {L : D ⥤ D} {F G H K : C ⥤ D} (α : F ≅ G) (β : G ≅ H ⋙ L) (κ : L ≅ 𝟭 D)
    (τ : H ≅ K) (M : C) {S : A}
    {r₀ : S ⟶ J.obj (F.obj M)} {r₁ : S ⟶ J.obj (G.obj M)}
    {r₂ : S ⟶ J.obj (H.obj M)} {r₃ : J.obj (H.obj M) ⟶ J.obj (L.obj (H.obj M))}
    {r₄ : S ⟶ J.obj (K.obj M)}
    (ha : r₀ ≫ J.map (α.hom.app M) = r₁)
    (hb : r₁ ≫ J.map (β.hom.app M) = r₂ ≫ r₃)
    (hc : r₃ ≫ J.map (κ.hom.app (H.obj M)) = 𝟙 _)
    (hd : r₂ ≫ J.map (τ.hom.app M) = r₄) :
    r₀ ≫ J.map ((compWhiskerIdTransport α β κ τ).hom.app M) = r₄ := by
  simp only [comp_whisker_id_transport_app, J.map_comp, ← Category.assoc, ha, hb]
  rw [Category.assoc r₂ r₃, hc, Category.comp_id, hd]

private theorem sections_restriction_of_factors_nat {C D A : Type*}
    [Category C] [Category D] [Category A] (J : D ⥤ A) {I : C ⥤ A}
    {L : D ⥤ D} {F G H K : C ⥤ D} (α : F ≅ G) (β : G ≅ H ⋙ L) (κ : L ≅ 𝟭 D)
    (τ : H ≅ K) (r₀ : I ⟶ F ⋙ J) (r₁ : I ⟶ G ⋙ J) (r₂ : I ⟶ H ⋙ J)
    (r₃ : J ⟶ L ⋙ J) (r₄ : I ⟶ K ⋙ J)
    (ha : r₀ ≫ Functor.whiskerRight α.hom J = r₁)
    (hb : r₁ ≫ Functor.whiskerRight β.hom J = r₂ ≫ Functor.whiskerLeft H r₃)
    (hc : r₃ ≫ Functor.whiskerRight κ.hom J = (Functor.leftUnitor J).inv)
    (hd : r₂ ≫ Functor.whiskerRight τ.hom J = r₄) :
    r₀ ≫ Functor.whiskerRight (compWhiskerIdTransport α β κ τ).hom J = r₄ := by
  refine NatTrans.ext (funext fun M ↦ ?_)
  exact sections_restriction_of_factors J α β κ τ M (NatTrans.congr_app ha M)
    (NatTrans.congr_app hb M) (NatTrans.congr_app hc (H.obj M)) (NatTrans.congr_app hd M)

private theorem moduleSectionsToUpperStar_congr_nat {X Y : Scheme.{u}} {f g : X ⟶ Y}
    (h : f = g) : ρ f ≫ Functor.whiskerRight (CondensedRing.upperStarCongr Λ h).hom (Γₘ X) =
      ρ g :=
  NatTrans.ext (funext fun M ↦ moduleSectionsToUpperStar_congr Λ h M)

private theorem moduleSectionsToUpperStar_comp_nat {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ρ (f ≫ g) ≫ Functor.whiskerRight (CondensedRing.upperStarComp Λ f g).hom (Γₘ X) =
      ρ g ≫ Functor.whiskerLeft (f* g) (ρ f) :=
  NatTrans.ext (funext fun M ↦ moduleSectionsToUpperStar_comp Λ f g M)

private theorem moduleSectionsToUpperStar_iso_nat {X Y : Scheme.{u}} (e : X ≅ Y) :
    ρ e.hom ≫ Functor.whiskerRight (CondensedRing.upperStarIsoLowerStarInv Λ e).hom (Γₘ X) =
      (γ e.inv).inv :=
  NatTrans.ext (funext fun M ↦ moduleSectionsToUpperStar_iso Λ e M)

private theorem moduleSectionsToUpperStar_absFrobenius_nat {Y : Scheme.{u}} {p : ℕ} (hp : p.Prime)
    (hY : (p : Γ(Y, ⊤)) = 0) (n : ℕ) :
    ρ (Y.iterateFrobenius hp hY n) ≫
      Functor.whiskerRight (CondensedRing.upperStarIterateFrobeniusIso Λ hp hY n).hom (Γₘ Y) =
      (Functor.leftUnitor (Γₘ Y)).inv :=
  NatTrans.ext (funext fun M ↦ moduleSectionsToUpperStar_absFrobenius Λ hp hY n M)

private theorem moduleSectionsToUpperStar_factor {X Y : Scheme.{u}} {f : Y ⟶ X}
    (g : Y ⟶ Y) (e : Y ≅ X) (h : f = g ≫ e.hom)
    (κ : f* g ≅ 𝟭 (Mₛ Y))
    (hg : ρ g ≫ Functor.whiskerRight κ.hom (Γₘ Y) = (Functor.leftUnitor (Γₘ Y)).inv) :
    ρ f ≫ Functor.whiskerRight (compWhiskerIdTransport (CondensedRing.upperStarCongr Λ h)
      (CondensedRing.upperStarComp Λ g e.hom) κ
      (CondensedRing.upperStarIsoLowerStarInv Λ e)).hom (Γₘ Y) = (γ e.inv).inv :=
  sections_restriction_of_factors_nat (Γₘ Y) (CondensedRing.upperStarCongr Λ h)
    (CondensedRing.upperStarComp Λ g e.hom) κ (CondensedRing.upperStarIsoLowerStarInv Λ e)
    (ρ f) (ρ (g ≫ e.hom)) (ρ e.hom) (ρ g) (γ e.inv).inv
    (moduleSectionsToUpperStar_congr_nat Λ h) (moduleSectionsToUpperStar_comp_nat Λ g e.hom)
    hg (moduleSectionsToUpperStar_iso_nat Λ e)

/-- The factorization of inverse image into transport by the inverse isomorphism. -/
def frobeniusPushforwardIso {X Y : Scheme.{u}} {p : ℕ} (hp : p.Prime)
    (hY : (p : Γ(Y, ⊤)) = 0) (n : ℕ) {f : Y ⟶ X} (e : Y ≅ X)
    (h : f = Y.iterateFrobenius hp hY n ≫ e.hom) : f* f ≅ f_* e.inv :=
  compWhiskerIdTransport (CondensedRing.upperStarCongr Λ h)
    (CondensedRing.upperStarComp Λ (Y.iterateFrobenius hp hY n) e.hom)
    (CondensedRing.upperStarIterateFrobeniusIso Λ hp hY n)
    (CondensedRing.upperStarIsoLowerStarInv Λ e)

/-- Under the Frobenius inverse-image comparison, restriction of sections agrees with
transport by the inverse isomorphism. -/
theorem moduleSectionsToUpperStar_frobenius {X Y : Scheme.{u}} {p : ℕ} (hp : p.Prime)
    (hY : (p : Γ(Y, ⊤)) = 0) (n : ℕ) {f : Y ⟶ X} (e : Y ≅ X)
    (h : f = Y.iterateFrobenius hp hY n ≫ e.hom) :
    ρ f ≫ Functor.whiskerRight (frobeniusPushforwardIso Λ hp hY n e h).hom (Γₘ Y) =
      (γ e.inv).inv :=
  moduleSectionsToUpperStar_factor Λ _ e h (CondensedRing.upperStarIterateFrobeniusIso Λ hp hY n)
    (moduleSectionsToUpperStar_absFrobenius_nat Λ hp hY n)

end Modules

private theorem sections_pullback_of_comp {C D A : Type*} [Category C] [Category D] [Category A]
    {G : C ⥤ D} {J : D ⥤ A} {I : C ⥤ A} (γ : G ⋙ J ≅ I)
    {M N : C} (η : M ⟶ N) {U V : D} {T : A}
    {s : G.obj M ⟶ V} {a : G.obj N ⟶ U} {b : U ⟶ V}
    {k : J.obj V ⟶ T} {l : J.obj U ⟶ T} {d : I.obj N ⟶ T}
    (h : s = G.map η ≫ a ≫ b) (hb : J.map b ≫ k = l)
    (ha : J.map a ≫ l = γ.hom.app N ≫ d) :
    γ.inv.app M ≫ J.map s ≫ k = I.map η ≫ d := by
  simp only [h, J.map_comp, Category.assoc, hb, ha]
  change γ.inv.app M ≫ (G ⋙ J).map η ≫ γ.hom.app N ≫ d = _
  rw [← γ.inv.naturality_assoc η, Iso.inv_hom_id_app_assoc]

private theorem moduleSections_pointPullback_of_formula
    {Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ] [IsCommMonObj Λ]
    {X Y S : Scheme.{u}} (f : Y ⟶ X) (p : X ⟶ S) (q : Y ⟶ S) (w : f ≫ p = q)
    (M : CondensedModules Λ X)
    (s : (CondensedRing.lowerStar Λ p).obj M ⟶
      (CondensedRing.lowerStar Λ q).obj ((CondensedRing.upperStar Λ f).obj M))
    (h : s = (CondensedRing.lowerStar Λ p).map ((CondensedRing.upperStarLowerStarAdjunction Λ f).unit.app M) ≫
      (CondensedRing.lowerStarComp Λ f p).hom.app ((CondensedRing.upperStar Λ f).obj M) ≫
      (CondensedRing.lowerStarCongr Λ w).hom.app ((CondensedRing.upperStar Λ f).obj M)) :
    (moduleSectionsLowerStarIso Λ p).inv.app M ≫ (moduleSections Λ S).map s ≫
      (moduleSectionsLowerStarIso Λ q).hom.app ((CondensedRing.upperStar Λ f).obj M) =
        (moduleSectionsToUpperStar Λ f).app M := by
  let Mf := (CondensedRing.upperStar Λ f).obj M
  let η := (CondensedRing.upperStarLowerStarAdjunction Λ f).unit.app M
  change _ = (moduleSections Λ X).map η ≫ (moduleSectionsLowerStarIso Λ f).hom.app Mf
  exact sections_pullback_of_comp (moduleSectionsLowerStarIso Λ p) η h
    (moduleSectionsLowerStarIso_congr Λ w Mf) (moduleSectionsLowerStarIso_comp Λ f p Mf)

theorem moduleSections_pointPullback (ℓ : ℕ) [Fact ℓ.Prime]
    {X Y S : Scheme.{u}} (f : Y ⟶ X) (p : X ⟶ S) (q : Y ⟶ S) (w : f ≫ p = q)
    (M : Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (Profinite.padicAlgClRingObj ℓ) X)) :
    (moduleSectionsLowerStarIso (Profinite.padicAlgClRingObj ℓ) p).inv.app M ≫
      (moduleSections (Profinite.padicAlgClRingObj ℓ) S).map ((pointPullback ℓ f p q w).app M) ≫
      (moduleSectionsLowerStarIso (Profinite.padicAlgClRingObj ℓ) q).hom.app
        ((CondensedRing.upperStar (Profinite.padicAlgClRingObj ℓ) f).obj M) =
      (moduleSectionsToUpperStar (Profinite.padicAlgClRingObj ℓ) f).app M :=
  moduleSections_pointPullback_of_formula f p q w M _ (pointPullback_app ℓ f p q w M)

end Langlands.Geometry.LambdaAdicWeilSheaf
