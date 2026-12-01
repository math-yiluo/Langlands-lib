import Langlands.Geometry.EtaleTorsorGaloisCovering
import Langlands.Geometry.EtaleCohomologyDiagram

/-! # Section trace along a finite geometric étale torsor -/

noncomputable section

universe u

namespace Langlands.Geometry.EtaleTorsorTrace

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.Cohomology Langlands.Shimura.Coefficients Langlands.Geometry.EtalePullback

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {X : Scheme.{u}} {Γ : Type u} [Group Γ] (P : Action X.Etale Γ)

/-- The structure map of the total scheme of the torsor. -/
abbrev proj : P.V.left ⟶ X := P.V.hom

/-- The deck automorphism of the total scheme of the torsor given by `γ`. -/
abbrev deck (γ : Γ) : P.V.left ⟶ P.V.left := (P.ρ γ).asHom.left

theorem deck_comp (γ : Γ) : deck P γ ≫ proj P = proj P :=
  MorphismProperty.Over.w (P.ρ γ).asHom

/-- The final object of the small étale site of the total scheme, seen over `X`. -/
abbrev topObj : X.Etale := (siteMap (proj P)).obj (⊤_ P.V.left.Etale)

/-- The section of the final object of the small étale site of the total scheme over it. -/
def fromV : P.V ⟶ topObj P :=
  MorphismProperty.Over.homMk (terminal.from (Scheme.Etale.mk (𝟙 P.V.left))).left (by
    have h := MorphismProperty.Over.w (terminal.from (Scheme.Etale.mk (𝟙 P.V.left)))
    change _ ≫ (⊤_ P.V.left.Etale).hom ≫ P.V.hom = P.V.hom
    rw [← Category.assoc, h]
    exact Category.id_comp _)

/-- The structure map of the final object of the small étale site of the total scheme. -/
def toV : topObj P ⟶ P.V :=
  MorphismProperty.Over.homMk (⊤_ P.V.left.Etale).hom rfl

theorem fromV_left_hom :
    (fromV P).left ≫ (⊤_ P.V.left.Etale).hom = 𝟙 P.V.left :=
  MorphismProperty.Over.w (terminal.from (Scheme.Etale.mk (𝟙 P.V.left)))

/-- Two endomorphisms of `topObj P` lying over the same deck automorphism agree. -/
theorem topObj_hom_ext (γ : Γ) (a b : topObj P ⟶ topObj P)
    (ha : a.left ≫ (⊤_ P.V.left.Etale).hom = (⊤_ P.V.left.Etale).hom ≫ deck P γ)
    (hb : b.left ≫ (⊤_ P.V.left.Etale).hom = (⊤_ P.V.left.Etale).hom ≫ deck P γ) :
    a = b := by
  let a' : (siteMap (deck P γ)).obj (⊤_ P.V.left.Etale) ⟶ ⊤_ P.V.left.Etale :=
    MorphismProperty.Over.homMk a.left ha
  let b' : (siteMap (deck P γ)).obj (⊤_ P.V.left.Etale) ⟶ ⊤_ P.V.left.Etale :=
    MorphismProperty.Over.homMk b.left hb
  have h : a' = b' := terminalIsTerminal.hom_ext _ _
  exact MorphismProperty.Over.Hom.ext (congrArg (fun m => m.left) h)

variable (R : Type u) [CommRing R]

/-- Components of the restriction identification for an equality of étale morphisms. -/
theorem restrictionCongr_hom_app_app {Y : Scheme.{u}} {f g : Y ⟶ X} [Etale f] [Etale g]
    (h : f = g) (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} R)) (W : Y.Etale) :
    ((restrictionCongr R h).hom.app F).hom.app (op W) =
      F.obj.map (MorphismProperty.Over.homMk (𝟙 W.left) (by subst h; simp) :
        (siteMap g).obj W ⟶ (siteMap f).obj W).op := by
  subst h
  rw [show (MorphismProperty.Over.homMk (𝟙 W.left) (by simp) :
      (siteMap f).obj W ⟶ (siteMap f).obj W) = 𝟙 _ from
    MorphismProperty.Over.Hom.ext rfl, op_id, F.obj.map_id]
  rfl

/-- Components of the restriction identification for a composite of étale morphisms. -/
theorem restrictionComp_hom_app_app {Y Z : Scheme.{u}} (f : Y ⟶ X) [Etale f]
    (g : Z ⟶ Y) [Etale g] (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} R)) (W : Z.Etale) :
    ((restrictionComp f (ModuleCat.{u} R) g).hom.app F).hom.app (op W) =
      F.obj.map (MorphismProperty.Over.homMk (𝟙 W.left) (by simp) :
        (siteMap (g ≫ f)).obj W ⟶ (siteMap f).obj ((siteMap g).obj W)).op := by
  dsimp [restrictionComp]
  congr 1

variable [Fintype Γ] (hP : IsFiniteGeometricTorsor X P)

/-- The section trace on sections over `P.V`, natural in the sheaf. -/
def traceNat :
    (sheafSections X.smallEtaleTopology (ModuleCat.{u} R)).obj (op P.V) ⟶
      (sheafSections X.smallEtaleTopology (ModuleCat.{u} R)).obj (op (⊤_ X.Etale)) where
  app F := ModuleCat.ofHom ((galoisCovering P hP).traceSections F)
  naturality F F' φ := by
    ext s
    exact ((galoisCovering P hP).traceSections_naturality F φ s).symm

/-- Restriction of sections from `topObj P` to `P.V`, as a natural transformation. -/
def fromVNat :
    restriction (proj P) (ModuleCat.{u} R) ⋙
        (sheafSections P.V.left.smallEtaleTopology (ModuleCat.{u} R)).obj
          (op (⊤_ P.V.left.Etale)) ⟶
      (sheafSections X.smallEtaleTopology (ModuleCat.{u} R)).obj (op P.V) where
  app F := F.obj.map (fromV P).op
  naturality _ _ φ := (φ.hom.naturality _).symm

/-- The trace from the global sections of the restriction of a sheaf to the total scheme of a
finite geometric étale torsor to the global sections of the sheaf. -/
def sectionTrace :
    restriction (proj P) (ModuleCat.{u} R) ⋙ EtaleDerivedSections.sections P.V.left R ⟶
      EtaleDerivedSections.sections X R :=
  Functor.whiskerLeft (restriction (proj P) (ModuleCat.{u} R))
      (EtaleDerivedSections.sectionsIso P.V.left R).hom ≫
    fromVNat P R ≫ traceNat P R hP ≫ (EtaleDerivedSections.sectionsIso X R).inv

/-- The deck identification `σ^* π^* ≅ π^*` of restriction functors. -/
def deckCoeff (γ : Γ) :
    restriction (proj P) (ModuleCat.{u} R) ⋙ restriction (deck P γ) (ModuleCat.{u} R) ≅
      restriction (proj P) (ModuleCat.{u} R) :=
  restrictionComp (proj P) (ModuleCat.{u} R) (deck P γ) ≪≫ restrictionCongr R (deck_comp P γ)

/-- The section map of the deck transformation `γ` on global sections of restricted sheaves. -/
def deckSections (γ : Γ) :
    restriction (proj P) (ModuleCat.{u} R) ⋙ EtaleDerivedSections.sections P.V.left R ⟶
      restriction (proj P) (ModuleCat.{u} R) ⋙ EtaleDerivedSections.sections P.V.left R :=
  Functor.whiskerLeft (restriction (proj P) (ModuleCat.{u} R)) (sectionsMap (deck P γ) R) ≫
    Functor.whiskerRight (deckCoeff P R γ).hom (EtaleDerivedSections.sections P.V.left R)

omit [Fintype Γ] in
theorem terminal_from_topObj :
    terminal.from (topObj P) = toV P ≫ (galoisCovering P hP).p :=
  terminalIsTerminal.hom_ext _ _

omit [Fintype Γ] in
theorem fromV_terminal_from :
    fromV P ≫ terminal.from (topObj P) = (galoisCovering P hP).p :=
  terminalIsTerminal.hom_ext _ _

/-- Restriction followed by the section trace is multiplication by the order of the group. -/
theorem sectionsMap_sectionTrace :
    sectionsMap (proj P) R ≫ sectionTrace P R hP = Fintype.card Γ • 𝟙 _ := by
  apply NatTrans.ext
  funext F
  rw [NatTrans.comp_app, NatTrans.app_nsmul, NatTrans.id_app]
  simp only [sectionsMap, sectionTrace, NatTrans.comp_app, Functor.whiskerLeft_app,
    Category.assoc, Iso.inv_hom_id_app_assoc]
  have h : (terminalSectionsMap (proj P) (ModuleCat.{u} R)).app F ≫ (fromVNat P R).app F ≫
      (traceNat P R hP).app F = Fintype.card Γ • 𝟙 _ := by
    ext s
    change (galoisCovering P hP).traceSections F
        (F.obj.map (fromV P).op (F.obj.map (terminal.from (topObj P)).op s)) = _
    rw [GaloisCovering.map_map_apply, fromV_terminal_from P hP,
      GaloisCovering.traceSections_restrict]
    rfl
  rw [reassoc_of% h, Preadditive.nsmul_comp, Category.id_comp, Preadditive.comp_nsmul,
    Iso.hom_inv_id_app]

omit [Fintype Γ] in
/-- On sections over the final object, the deck section map is restriction along a deck
endomorphism of `topObj P`. -/
theorem terminalSectionsMap_deckCoeff (γ : Γ) (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} R)) :
    (terminalSectionsMap (deck P γ) (ModuleCat.{u} R)).app
        ((restriction (proj P) (ModuleCat.{u} R)).obj F) ≫
      ((deckCoeff P R γ).hom.app F).hom.app (op (⊤_ P.V.left.Etale)) =
    F.obj.map (toV P ≫ (P.ρ γ).asHom ≫ fromV P).op := by
  have h1 : (terminalSectionsMap (deck P γ) (ModuleCat.{u} R)).app
        ((restriction (proj P) (ModuleCat.{u} R)).obj F) =
      F.obj.map ((siteMap (proj P)).map
        (terminal.from ((siteMap (deck P γ)).obj (⊤_ P.V.left.Etale)))).op := rfl
  have h2 : ((deckCoeff P R γ).hom.app F).hom.app (op (⊤_ P.V.left.Etale)) =
      ((restrictionComp (proj P) (ModuleCat.{u} R) (deck P γ)).hom.app F).hom.app
          (op (⊤_ P.V.left.Etale)) ≫
        ((restrictionCongr R (deck_comp P γ)).hom.app F).hom.app (op (⊤_ P.V.left.Etale)) :=
    rfl
  rw [h1, h2, restrictionComp_hom_app_app, restrictionCongr_hom_app_app, ← F.obj.map_comp,
    ← F.obj.map_comp, ← op_comp, ← op_comp]
  congr 2
  apply topObj_hom_ext P γ
  · change (𝟙 _ ≫ 𝟙 _ ≫
      (terminal.from ((siteMap (deck P γ)).obj (⊤_ P.V.left.Etale))).left) ≫
        (⊤_ P.V.left.Etale).hom = _
    rw [Category.id_comp, Category.id_comp]
    exact MorphismProperty.Over.w _
  · change ((⊤_ P.V.left.Etale).hom ≫ deck P γ ≫ (fromV P).left) ≫
      (⊤_ P.V.left.Etale).hom = _
    rw [Category.assoc, Category.assoc, fromV_left_hom, Category.comp_id]

/-- Tracing and then restricting back to the total scheme is the sum of the deck section
maps. -/
theorem sectionTrace_sectionsMap :
    sectionTrace P R hP ≫ sectionsMap (proj P) R = ∑ γ : Γ, deckSections P R γ := by
  apply NatTrans.ext
  funext F
  rw [NatTrans.comp_app, NatTrans.app_sum]
  have htr : (fromVNat P R).app F ≫ (traceNat P R hP).app F ≫
      (terminalSectionsMap (proj P) (ModuleCat.{u} R)).app F =
        ∑ γ : Γ, F.obj.map (toV P ≫ (P.ρ γ).asHom ≫ fromV P).op := by
    ext s
    change F.obj.map (terminal.from (topObj P)).op
        ((galoisCovering P hP).traceSections F (F.obj.map (fromV P).op s)) = _
    rw [terminal_from_topObj P hP, op_comp, F.obj.map_comp, ConcreteCategory.comp_apply,
      GaloisCovering.restrict_traceSections]
    simp only [map_sum, GaloisCovering.map_map_apply, ModuleCat.hom_sum, LinearMap.sum_apply]
    rfl
  simp only [sectionsMap, sectionTrace, deckSections, NatTrans.comp_app,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Category.assoc,
    Iso.inv_hom_id_app_assoc]
  rw [reassoc_of% htr, Preadditive.sum_comp, Preadditive.comp_sum]
  apply Finset.sum_congr rfl
  intro γ _
  rw [← (EtaleDerivedSections.sectionsIso P.V.left R).inv.naturality]
  erw [reassoc_of% terminalSectionsMap_deckCoeff P R γ F]

end Langlands.Geometry.EtaleTorsorTrace
