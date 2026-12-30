import Langlands.Ngo.Hitchin.BunStack
import Langlands.Ngo.Hitchin.UnitComponents
import Langlands.Ngo.Hitchin.GmFrameProof
import Langlands.CategoryTheory.Sites.StackComposite

/-! # Frames on the covering scheme for torsors under the restriction of units -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits CategoryTheory.Bicategory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open Langlands.GroupScheme.FppfTorsor.ArrowDescent
open Langlands.AlgebraicGeometry.Picard
open Langlands.AlgebraicGeometry.AlgebraicSpace.WeilRestrictionBaseChange
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.UnitBun

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000

variable {B : Scheme.{u}} {X Z : Over B} (p : Z ⟶ X)
  {S T : Over B} {V W : Over X.left}

abbrev baseMap (X : Over B) {S T : Over B} (f : S ⟶ T) := (Over.pullback X.hom).map f
abbrev upMap (Z : Over B) {S T : Over B} (f : S ⟶ T) := (relativeSpace Z.hom).map f
abbrev space (p : Z ⟶ X) (V : Over X.left) := pullback V.hom p.left
abbrev above (p : Z ⟶ X) (V : Over X.left) := pullback.snd V.hom p.left
abbrev testMap (p : Z ⟶ X) {V W : Over X.left} (i : W ⟶ V) := (relativeSpace p.left).map i
abbrev line (Z : Over B) (T : Over B) := PicardGroupoid (family Z T).left
abbrev bundle (J : CommGroupScheme X.left) (T : Over B) := Obj J.toGrp (family X T)

/-- The map `V ×_X Z → T ×_B Z` for a test `V → T ×_B X`. -/
def leg (a : V ⟶ family X T) : space p V ⟶ (family Z T).left :=
  (unitFamilySquare p T).lift (above p V) (pullback.fst V.hom p.left ≫ a.left)
    (by rw [Category.assoc, Over.w, pullback.condition])

@[reassoc (attr := simp)] lemma leg_above (a : V ⟶ family X T) :
    leg p a ≫ (family Z T).hom = above p V := (unitFamilySquare p T).lift_fst _ _ _

@[reassoc (attr := simp)] lemma leg_base (a : V ⟶ family X T) :
    leg p a ≫ unitFamilyMap p T = pullback.fst V.hom p.left ≫ a.left :=
  (unitFamilySquare p T).lift_snd _ _ _

@[reassoc] lemma leg_natural (i : W ⟶ V) (a : V ⟶ family X T) (b : W ⟶ family X T)
    (h : i ≫ a = b) : testMap p i ≫ leg p a = leg p b := by
  subst b
  apply (unitFamilySquare p T).hom_ext
  · rw [Category.assoc, leg_above, leg_above]; exact relativeSpace_map_snd _ _
  · rw [Category.assoc, leg_base, leg_base, ← Category.assoc]
    change (pullback.lift _ _ _ ≫ pullback.fst _ _) ≫ _ = _
    rw [pullback.lift_fst, Category.assoc, Over.comp_left]

lemma family_natural (f : S ⟶ T) :
    upMap Z f ≫ unitFamilyMap p T = unitFamilyMap p S ≫ (baseMap X f).left := by
  apply pullback.hom_ext <;>
    simp [unitFamilyMap, upMap, relativeSpace, baseMap, projection, family]

lemma leg_comp (f : S ⟶ T) (a : V ⟶ family X S) :
    leg p a ≫ upMap Z f = leg p (a ≫ baseMap X f) := by
  apply (unitFamilySquare p T).hom_ext
  · rw [Category.assoc, show upMap Z f ≫ (family Z T).hom = (family Z S).hom from
      relativeSpace_map_snd _ _, leg_above, leg_above]
  · rw [Category.assoc, family_natural, leg_base_assoc, leg_base, Over.comp_left]

lemma leg_square (a : V ⟶ family X T) :
    IsPullback (pullback.fst V.hom p.left) (leg p a) a.left (unitFamilyMap p T) := by
  refine (IsPullback.of_right ?_ (leg_base p a) (unitFamilySquare p T)).flip
  rw [leg_above, Over.w]
  exact (IsPullback.of_hasPullback _ _).flip

/-- Identify a test of the base-changed cover with the test of the original cover. -/
def change (a : V ⟶ family X T) : Over.mk (leg p a) ≅
    (Over.pullback (unitFamilyMap p T)).obj (Over.mk a.left) :=
  Over.isoMk (leg_square p a).isoPullback (leg_square p a).isoPullback_hom_snd

@[reassoc (attr := simp)] lemma change_fst (a : V ⟶ family X T) :
    (change p a).hom.left ≫ pullback.fst a.left (unitFamilyMap p T) =
      pullback.fst V.hom p.left := (leg_square p a).isoPullback_hom_fst

@[reassoc (attr := simp)] lemma change_snd (a : V ⟶ family X T) :
    (change p a).hom.left ≫ pullback.snd a.left (unitFamilyMap p T) = leg p a :=
  (leg_square p a).isoPullback_hom_snd

abbrev testArrow {R : Scheme.{u}} {V W Y : Over R} {a : V ⟶ Y} {b : W ⟶ Y}
    (i : W ⟶ V) (h : i ≫ a = b) :
    Over.mk b.left ⟶ Over.mk a.left := Over.homMk i.left (congrArg (·.left) h)

abbrev legArrow {a : V ⟶ family X T} {b : W ⟶ family X T} (i : W ⟶ V) (h : i ≫ a = b) :
    Over.mk (leg p b) ⟶ Over.mk (leg p a) := Over.homMk (testMap p i) (leg_natural p i a b h)

lemma change_natural {a : V ⟶ family X T} {b : W ⟶ family X T} (i : W ⟶ V) (h : i ≫ a = b) :
    (change p b).hom ≫ (Over.pullback (unitFamilyMap p T)).map (testArrow i h) =
      legArrow p i h ≫ (change p a).hom := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · simp only [Over.comp_left, Over.pullback_map_left, Category.assoc, pullback.lift_fst,
      change_fst, change_fst_assoc, testArrow, legArrow, Over.homMk_left, Over.mk_hom]
    exact (pullback.lift_fst _ _ _).symm
  · simp only [Over.comp_left, Over.pullback_map_left, Category.assoc, pullback.lift_snd,
      change_snd, testArrow, legArrow, Over.homMk_left, Over.mk_hom, leg_natural p i a b h]

variable {J : CommGroupScheme X.left} (E : UnitRestriction p.left J)

private abbrev forgetTest (a : V ⟶ family X T) :
    (Over.map (family X T).hom).obj (Over.mk a.left) ⟶ V :=
  Over.homMk (𝟙 V.left) ((Category.id_comp _).trans (Over.w a).symm)

private lemma change_cancel (a : V ⟶ family X T) :
    (change p a).hom.left ≫ (testIso (unitFamilySquare p T) (Over.mk a.left)).hom.left ≫
      ((Over.pullback p.left).map (forgetTest a)).left = 𝟙 (space p V) := by
  apply pullback.hom_ext
  · simp only [Category.assoc, Over.pullback_map_left, pullback.lift_fst]
    erw [testIso_hom_fst_assoc (unitFamilySquare p T) (Over.mk a.left), change_fst_assoc p a,
      Category.id_comp]
    exact Category.comp_id _
  · simp only [Category.assoc, Over.pullback_map_left, pullback.lift_snd]
    erw [testIso_hom_snd (unitFamilySquare p T) (Over.mk a.left), change_snd_assoc p a,
      leg_above, Category.id_comp]

lemma scalar_change (a : V ⟶ family X T) (g : V ⟶ J.X) :
    Units.map (change p a).hom.left.appTop.hom.toMonoidHom
        ((E.baseChange (unitFamilySquare p T)).points (Over.mk a.left) (groupPt J.toGrp a g)) =
      E.points V g := by
  have he : baseChangePointsEquiv (family X T).hom J.toGrp (Over.mk a.left)
      (groupPt J.toGrp a g) = forgetTest a ≫ g := by
    apply Over.OverMorphism.ext
    rw [baseChangePointsEquiv_left, groupPt_left, Over.comp_left]
    exact (Category.id_comp _).symm
  apply Units.ext
  change (change p a).hom.left.appTop
    ((testIso (unitFamilySquare p T) (Over.mk a.left)).hom.left.appTop
      (E.points _ (baseChangePointsEquiv (family X T).hom J.toGrp (Over.mk a.left)
        (groupPt J.toGrp a g))).val) = _
  rw [he, E.natural]
  have hx := congrArg (fun f => f.appTop (E.points V g).val) (change_cancel p a)
  simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, Scheme.Hom.id_appTop] at hx
  exact hx

local notation "𝓕" => PicardGroupoid.pseudofunctor
abbrev trivial (Y : Scheme.{u}) := Core.mk (LineBundle.trivial Y)
abbrev pb {Y Y' : Scheme.{u}} (f : Y' ⟶ Y) := PicardGroupoid.pullback f

/-- Use the same source line, pulled back from `Z`, for all frames over the test. -/
abbrev Frame (L : line Z T) (a : V ⟶ family X T) :=
  (pb (above p V)).obj (trivial Z.left) ⟶ (pb (leg p a)).obj L

abbrev scale (V : Over X.left) (g : V ⟶ J.X) :=
  PicardGroupoid.unitHomEquiv ((LineBundle.pullback (above p V)).obj (LineBundle.trivial Z.left))
    (E.points V g)

/-- A pointwise description of a torsor by frames, including restriction and scalars. -/
structure Framing {T : Over B} (L : line Z T) (P : bundle (X := X) J T) where
  eval : ∀ {V : Over X.left} (a : V ⟶ family X T), Pt P a ≃ Frame p L a
  natural : ∀ {V W : Over X.left} {a : V ⟶ family X T} {b : W ⟶ family X T}
    (i : W ⟶ V) (h : i ≫ a = b) (x : Pt P a),
    eval b (testArrow i h ≫ x) = pullHom (F := 𝓕) (eval a x) (testMap p i)
      (above p W) (leg p b) (relativeSpace_map_snd _ _) (leg_natural p i a b h)
  scalar : ∀ {V : Over X.left} (a : V ⟶ family X T) (g : V ⟶ J.X) (x : Pt P a),
    eval a (groupPt J.toGrp a g • x) = scale p E V g ≫ eval a x

/-- A trivialization above the parameter scheme, used only at this parameter. -/
def localTriv (Z : Over B) (T : Over B) :
    (pb (family Z T).hom).obj (trivial Z.left) ⟶
      (pb (𝟙 (family Z T).left)).obj (trivial (family Z T).left) :=
  GmFrame.trivialPull _ ≫ (PicardGroupoid.pullbackId _).inv.app _

def origin (a : V ⟶ family X T) : (pb (above p V)).obj (trivial Z.left) ⟶
    (pb (leg p a)).obj (trivial (family Z T).left) :=
  pullHom (F := 𝓕) (localTriv Z T) (leg p a) (above p V) (leg p a)
    (leg_above p a) (Category.comp_id _)

lemma origin_natural {a : V ⟶ family X T} {b : W ⟶ family X T}
    (i : W ⟶ V) (h : i ≫ a = b) :
    pullHom (F := 𝓕) (origin p a) (testMap p i) (above p W) (leg p b)
      (relativeSpace_map_snd _ _) (leg_natural p i a b h) = origin p b := by
  refine (pullHom_pullHom (F := 𝓕) (localTriv Z T) (leg p a) (above p V) (leg p a)
    (testMap p i) (above p W) (leg p b) (leg_above p a) (Category.comp_id _)
    (relativeSpace_map_snd _ _) (leg_natural p i a b h)).trans ?_
  have aux (k : space p W ⟶ (family Z T).left) (hk : k = leg p b)
      (h₁ : k ≫ (family Z T).hom = above p W) (h₂ : k ≫ 𝟙 _ = leg p b) :
      pullHom (F := 𝓕) (localTriv Z T) k (above p W) (leg p b) h₁ h₂ = origin p b := by
    subst k
    rfl
  exact aux _ (leg_natural p i a b h) _ _

section Realize

variable (A : UnitTorsorEquivalence (E.baseChange (unitFamilySquare p T)))
  (D : GmFrameEquivalence.{u})

/-- Frames followed by restriction of scalars and the morphism universe lift. -/
def realize : line Z T ≌ bundle (X := X) J T :=
  (A.lines D).trans ULiftHom.equiv

private def gmPoint (L : line Z T) (a : V ⟶ family X T) :
    Pt ((realize p E A D).functor.obj L) a ≃
      (Over.mk (leg p a) ⟶ ((D.equiv _).functor.obj L).X) :=
  (A.points ((D.equiv _).functor.obj L) (Over.mk a.left)).trans
    (Iso.homCongr (change p a).symm (Iso.refl _))

private lemma gmPoint_apply (L : line Z T) (a : V ⟶ family X T)
    (x : Pt ((realize p E A D).functor.obj L) a) :
    gmPoint p E A D L a x = (change p a).hom ≫ A.points ((D.equiv _).functor.obj L) _ x := by
  exact congrArg ((change p a).hom ≫ ·)
    (Category.comp_id (A.points ((D.equiv _).functor.obj L) (Over.mk a.left) x))

private lemma gmPoint_natural (L : line Z T) {a : V ⟶ family X T} {b : W ⟶ family X T}
    (i : W ⟶ V) (h : i ≫ a = b) (x : Pt ((realize p E A D).functor.obj L) a) :
    gmPoint p E A D L b (testArrow i h ≫ x) = legArrow p i h ≫ gmPoint p E A D L a x := by
  rw [gmPoint_apply, gmPoint_apply, A.restrict, ← Category.assoc, change_natural, Category.assoc]

private lemma gmPoint_scalar (L : line Z T) (a : V ⟶ family X T) (g : V ⟶ J.X)
    (x : Pt ((realize p E A D).functor.obj L) a) :
    gmPoint p E A D L a (groupPt J.toGrp a g • x) =
      ((change p a).hom ≫ (E.baseChange (unitFamilySquare p T)).gmPoints (Over.mk a.left)
        (groupPt J.toGrp a g)) • gmPoint p E A D L a x := by
  rw [gmPoint_apply, gmPoint_apply, A.scalar, ModObj.comp_smul]

private lemma gmPoint_map {L M : line Z T} (v : L ⟶ M) (a : V ⟶ family X T)
    (x : Pt ((realize p E A D).functor.obj L) a) :
    gmPoint p E A D M a (x ≫ (lower ((realize p E A D).functor.map v)).iso.hom) =
      gmPoint p E A D L a x ≫ ((D.equiv _).functor.map v).iso.hom := by
  rw [gmPoint_apply, gmPoint_apply, Category.assoc]
  exact congrArg ((change p a).hom ≫ ·) (A.map ((D.equiv _).functor.map v) x)

private def evaluate (L : line Z T) (a : V ⟶ family X T) :
    Pt ((realize p E A D).functor.obj L) a ≃ Frame p L a :=
  ((gmPoint p E A D L a).trans (D.frame L (Over.mk (leg p a)))).trans
    (Iso.homCongr (asIso (origin p a)).symm (Iso.refl _))

private lemma evaluate_apply (L : line Z T) (a : V ⟶ family X T)
    (x : Pt ((realize p E A D).functor.obj L) a) :
    evaluate p E A D L a x = origin p a ≫
      D.frame L (Over.mk (leg p a)) (gmPoint p E A D L a x) := by
  exact congrArg (origin p a ≫ ·)
    (Category.comp_id (D.frame L (Over.mk (leg p a)) (gmPoint p E A D L a x)))

/-- Restriction of frames, with the origin pulled from the fixed cover. -/
def canonical (L : line Z T) : Framing p E L ((realize p E A D).functor.obj L) where
  eval := evaluate p E A D L
  natural := by
    intro V W a b i h x
    rw [evaluate_apply, evaluate_apply, gmPoint_natural, D.restrict]
    rw [GmFrame.pullHom_comp (F := 𝓕) _ _ (testMap p i) (above p W) (leg p b) (leg p b)
      (relativeSpace_map_snd _ _) (leg_natural p i a b h) (leg_natural p i a b h),
      origin_natural p i h]
    rfl
  scalar := by
    intro V a g x
    rw [evaluate_apply, evaluate_apply, gmPoint_scalar, D.scalar, Gm.pointsEquiv_naturality]
    simp only [UnitRestriction.gmPoints, MulEquiv.trans_apply, MulEquiv.apply_symm_apply,
      scalar_change]
    exact ((reassoc_of% GmFrame.unitHomEquiv_comm (origin p a) (E.points V g)) _).symm

lemma canonical_map {L M : line Z T} (v : L ⟶ M) (a : V ⟶ family X T)
    (x : Pt ((realize p E A D).functor.obj L) a) :
    (canonical p E A D M).eval a (x ≫ (lower ((realize p E A D).functor.map v)).iso.hom) =
      (canonical p E A D L).eval a x ≫ (pb (leg p a)).map v := by
  change evaluate p E A D M a _ = evaluate p E A D L a _ ≫ _
  rw [evaluate_apply, evaluate_apply, gmPoint_map, D.map, Category.assoc]
  rfl

end Realize

end Langlands.Ngo.Hitchin.UnitBun
