import Langlands.Ngo.Hitchin.PicardPointComponents
import Langlands.Ngo.Hitchin.RigidifiedRepresentation
import Langlands.GroupScheme.IntegralTorsorPoint

/-! # Family atlases by forgetting a framing -/

noncomputable section
universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.AlgebraicGeometry.Stacks Langlands.GroupScheme
open Langlands.GroupScheme.FppfTorsor

namespace Langlands.Ngo.Hitchin.Framing
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {B Y : Scheme.{u}} (L : Over B ⥤ Over Y) (G : GroupScheme Y)

/-- The family over each parameter test is equipped with a marked scheme,
with a commutative square of marks for each restriction. -/
structure FamilyMarks where
  obj : ∀ T, Over (L.obj T).left
  map : ∀ {U T : Over B}, (U ⟶ T) → ((obj U).left ⟶ (obj T).left)
  comm : ∀ {U T : Over B} (f : U ⟶ T),
    map f ≫ (obj T).hom = (obj U).hom ≫ (L.map f).left

abbrev stack := Langlands.CategoryTheory.StackPullback.reindex L (classifying G)

abbrev equiv (T : Over B) : Fiber G (L.obj T) ≌ (stack L G).obj (.mk (op T)) :=
  ULiftHom.equiv

def val {T : Over B} (P : Fiber G (L.obj T)) :
    (isoClasses (stack L G)).obj (op T) :=
  classOf (F := stack L G) ((equiv L G T).functor.obj P)

theorem val_eq {T : Over B} {P Q : Fiber G (L.obj T)} :
    val L G P = val L G Q ↔ Nonempty (P ≅ Q) := by
  unfold val
  rw [classOf_eq_iff]
  exact ⟨fun ⟨e⟩ => ⟨(equiv L G T).inverse.mapIso e⟩,
    fun ⟨e⟩ => ⟨(equiv L G T).functor.mapIso e⟩⟩

theorem val_restrict {U T : Over B} (f : U ⟶ T) (P : Fiber G (L.obj T)) :
    (isoClasses (stack L G)).map f.op (val L G P) = val L G ((reindex G (L.map f)).obj P) :=
  rfl

variable {L} (M : FamilyMarks L)

abbrev Object (T : Over B) := FramedTorsor.Fiber G (L.obj T) (M.obj T)

abbrev res {U T : Over B} (f : U ⟶ T) (R : Object G M T) : Object G M U :=
  FramedTorsor.restrictObj G (L.map f) (M.map f) (M.comm f) R

/-- A scheme classifying framed torsors up to isomorphism. -/
structure Classifier where
  chart : Over B
  point : ∀ {T}, Object G M T → (T ⟶ chart)
  natural : ∀ {U T} (f : U ⟶ T) (R : Object G M T),
    point (res G M f R) = f ≫ point R
  equal : ∀ {T} (R S : Object G M T), point R = point S ↔ IsIsomorphic R S
  universal : Object G M chart
  unit : point universal = 𝟙 _

/-- A smooth surjective parameter scheme carrying a frame of a given
torsor, through which every frame after restriction factors. -/
structure FrameCover {T : Over B} (P : Fiber G (L.obj T)) where
  D : Over B
  p : D ⟶ T
  smooth : Smooth p.left
  surjective : Surjective p.left
  frame : M.obj D ⟶ ((reindex G (L.map p)).obj P).X
  lift : ∀ {U : Over B} (b : U ⟶ T) (r : (M.obj U).left ⟶ P.X.left),
    r ≫ P.X.hom = (M.obj U).hom ≫ (L.map b).left →
    ∃ j : U ⟶ D, j ≫ p = b ∧ M.map j ≫ frame.left ≫ FppfTorsor.projection G (L.map p) P = r

private theorem frame_comp {U V W : Over Y} {A : Over U.left} {Z : Over V.left}
    (f : U ⟶ V) (g : V ⟶ W) (d : U ⟶ W) (hd : f ≫ g = d)
    (l : A.left ⟶ Z.left) (hl : l ≫ Z.hom = A.hom ≫ f.left)
    (P : Fiber G W) (m : Z ⟶ ((reindex G g).obj P).X)
    (n : A ⟶ ((reindex G d).obj P).X)
    (h : l ≫ m.left ≫ FppfTorsor.projection G g P = n.left ≫ FppfTorsor.projection G d P) :
    IsIsomorphic (FramedTorsor.restrictObj G f l hl ⟨_, m⟩)
      (⟨_, n⟩ : FramedTorsor.Fiber G U A) := by
  subst d
  apply Groupoid.isIsomorphic_iff_nonempty_hom.mpr
  refine ⟨⟨reindexCompHom G f g P, ?_⟩⟩
  apply FramedTorsor.frame_ext G (f ≫ g) (P := P)
  rw [Over.comp_left, Category.assoc, reindexComp_projection]
  erw [FramedTorsor.restrictObj_projection_assoc G f l hl ⟨_, m⟩]
  exact h

variable {G M} {T : Over B} {P : Fiber G (L.obj T)}

def FrameCover.framed (D : FrameCover G M P) : Object G M D.D := ⟨_, D.frame⟩

/-- A frame in a restricted torsor is represented on the cover, with
the comparison of iterated and direct restrictions respecting the frame. -/
theorem FrameCover.point_lift (D : FrameCover G M P) (C : Classifier G M)
    {U : Over B} (b : U ⟶ T) (n : M.obj U ⟶ ((reindex G (L.map b)).obj P).X) :
    ∃ j : U ⟶ D.D, j ≫ D.p = b ∧ j ≫ C.point D.framed = C.point ⟨_, n⟩ := by
  let r := P.pullbackPointsEquiv (L.map b).left (M.obj U) n
  obtain ⟨j, hj, he⟩ := D.lift b r.left (Over.w r)
  refine ⟨j, hj, ?_⟩
  rw [← C.natural, C.equal]
  exact frame_comp G (L.map j) (L.map D.p) (L.map b) (by rw [← L.map_comp, hj])
    (M.map j) (M.comm j) P D.frame n he

/-- The overlap with the unframed chart can be covered by the scheme of
frames of the test torsor. -/
def Classifier.overlap (C : Classifier G M) (D : FrameCover G M P) :
    FamilyOverlap (val L G C.universal.torsor) (val L G P) where
  scheme := D.D
  chart := C.point D.framed
  test := D.p
  smooth := D.smooth
  surjective := D.surjective
  eq := by
    have h : IsIsomorphic (res G M (C.point D.framed) C.universal) D.framed :=
      (C.equal _ _).mp (by rw [C.natural, C.unit, Category.comp_id])
    obtain ⟨e⟩ := h
    rw [val_restrict, val_restrict, val_eq]
    exact ⟨(FramedTorsor.forget _ _).mapIso e⟩
  lift := by
    intro U a b h
    rw [val_restrict, val_restrict, val_eq] at h
    obtain ⟨e⟩ := h
    let R := res G M a C.universal
    let n := R.frame ≫ e.hom.iso.hom
    obtain ⟨j, hj, he⟩ := D.point_lift C b n
    have hn : C.point R = C.point ⟨_, n⟩ :=
      (C.equal _ _).mpr (Groupoid.isIsomorphic_iff_nonempty_hom.mpr ⟨⟨e.hom, rfl⟩⟩)
    refine ⟨j, ?_, hj⟩
    rw [he, ← hn, show R = res G M a C.universal from rfl, C.natural, C.unit, Category.comp_id]

/-- Forgetting the frame gives a family atlas on the presheaf of
isomorphism classes of unframed torsors. -/
def Classifier.atlas (C : Classifier G M)
    (covers : ∀ {T : Over B} (Q : Fiber G (L.obj T)), Nonempty (FrameCover G M Q)) :
    FamilyAtlas (isoClasses (stack L G)) where
  chart := C.chart
  obj := val L G C.universal.torsor
  cover := by
    intro T z
    apply Classical.choice
    obtain ⟨Q, rfl⟩ := Quotient.exists_rep z
    obtain ⟨D⟩ := covers ((equiv L G T).inverse.obj Q)
    exact ⟨C.overlap D⟩

variable (m : ∀ T : Over B, T.left ⟶ (L.obj T).left)
  (hm : ∀ {U T : Over B} (b : U ⟶ T), b.left ≫ m T = m U ≫ (L.map b).left)

/-- The marked scheme of a section is the parameter scheme itself. -/
def sectionMarks (hm : ∀ {U T : Over B} (b : U ⟶ T),
    b.left ≫ m T = m U ≫ (L.map b).left) : FamilyMarks L where
  obj T := Over.mk (m T)
  map f := f.left
  comm f := hm f

/-- A torsor under a smooth affine group is smooth by descent along itself. -/
theorem smooth [Smooth G.X.hom] [IsAffineHom G.X.hom]
    (Q : Fiber G (L.obj T)) : Smooth Q.X.hom := by
  let H := (GroupScheme.baseChange (L.obj T).hom).obj G
  have : Smooth H.X.hom := inferInstanceAs (Smooth (pullback.snd G.X.hom (L.obj T).hom))
  have : IsAffineHom H.X.hom :=
    isAffineHom_isStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback G.X.hom (L.obj T).hom) ‹IsAffineHom G.X.hom›
  have : IsAffineHom Q.X.hom := Q.affine
  exact IntegralTorsorPoint.smooth_of_isIso_leftSMul H Q.X Q.flat Q.surjective
    inferInstance Q.isIso_leftSMul

/-- For a single section the pullback of the torsor along the section
provides the space of frames. -/
def sectionCover [Smooth G.X.hom] [IsAffineHom G.X.hom]
    (Q : Fiber G (L.obj T)) : FrameCover G (sectionMarks m hm) Q := by
  let d := pullback.snd Q.X.hom (m T)
  let l := pullback.fst Q.X.hom (m T)
  let D : Over B := Over.mk (d ≫ T.hom)
  let p : D ⟶ T := Over.homMk d rfl
  have hl : l ≫ Q.X.hom = m D ≫ (L.map p).left :=
    pullback.condition.trans (hm p)
  let r := (Q.pullbackPointsEquiv (L.map p).left (Over.mk (m D))).symm (Over.homMk l hl)
  have hr : r.left ≫ FppfTorsor.projection G (L.map p) Q = l :=
    congrArg (fun x => x.left)
      ((Q.pullbackPointsEquiv (L.map p).left (Over.mk (m D))).apply_symm_apply (Over.homMk l hl))
  have := smooth (L := L) (G := G) Q
  have := Q.surjective
  refine ⟨D, p, inferInstanceAs (Smooth (pullback.snd Q.X.hom (m T))),
    inferInstanceAs (Surjective (pullback.snd Q.X.hom (m T))), r, ?_⟩
  intro U b a ha
  have e : a ≫ Q.X.hom = b.left ≫ m T := ha.trans (hm b).symm
  let j : U ⟶ D := Over.homMk (pullback.lift a b.left e) (by
    change _ ≫ pullback.snd Q.X.hom (m T) ≫ T.hom = _
    rw [pullback.lift_snd_assoc, Over.w])
  refine ⟨j, Over.OverMorphism.ext (pullback.lift_snd _ _ _), ?_⟩
  change j.left ≫ r.left ≫ FppfTorsor.projection G (L.map p) Q = a
  rw [hr]
  exact pullback.lift_fst _ _ _

end Langlands.Ngo.Hitchin.Framing

namespace Langlands.Ngo.Hitchin.RigidifiedRepresentation

open Framing

variable {B : Scheme.{u}} {X : Over B} {A : Over B} {C : Over X.left}
  {J : CommGroupScheme C.left} {a : Parameter X C A} {x : A ⟶ X}
  (E : RigidifiedRepresentation X J a x)

/-- The section of the family of curves obtained from the marked parameter. -/
abbrev marks (X : Over B) {C : Over X.left} (a : Parameter X C A) (x : A ⟶ X) :
    FamilyMarks (parameterTests X a) :=
  sectionMarks (L := parameterTests X a) (fun T => (markedTest X (testProjection A T ≫ x)).hom)
    (testMark_natural X a x)

/-- A rigidified Picard representation classifies the framed torsors. -/
def classifier : Classifier J.toGrp (marks X a x) where
  chart := E.group.X
  point := E.point
  natural := E.point_natural
  equal := E.point_eq_iff
  universal := E.universal
  unit := E.point_universal

/-- The smooth rigidified Picard scheme gives a family atlas on the
isomorphism classes of the original unframed Picard category. -/
def atlas [Smooth J.X.hom] [IsAffineHom J.X.hom] :
    FamilyAtlas (isoClasses (stack (parameterTests X a) J.toGrp)) :=
  E.classifier.atlas fun Q => ⟨sectionCover (L := parameterTests X a) (G := J.toGrp)
    (fun T => (markedTest X (testProjection A T ≫ x)).hom) (testMark_natural X a x) Q⟩

end Langlands.Ngo.Hitchin.RigidifiedRepresentation

namespace Langlands.Ngo.Hitchin.Framing

variable {B : Scheme.{u}} (X : Over B) (x : B ⟶ X.left) (hx : x ≫ X.hom = 𝟙 _)

/-- A fixed section on the original family induces markings on all tests. -/
def fixedMarks : FamilyMarks (Over.pullback X.hom) := by
  let m (T : Over B) := mark X (Over.homMk (T.hom ≫ x) (by rw [Category.assoc, hx, Category.comp_id]))
  refine sectionMarks (L := Over.pullback X.hom) m ?_
  intro U T f
  apply pullback.hom_ext <;> simp [m, mark]

variable {X x hx} {G : GroupScheme X.left}

/-- Framed classification at a single section supplies an unframed Bun
atlas for smooth affine structure groups. -/
def fixedAtlas [Smooth G.X.hom] [IsAffineHom G.X.hom]
    (C : Classifier G (fixedMarks X x hx)) :
    FamilyAtlas (isoClasses (bunStack X G)) := by
  apply C.atlas
  intro T Q
  unfold fixedMarks
  exact ⟨sectionCover _ (fixedMarks X x hx).comm Q⟩

end Langlands.Ngo.Hitchin.Framing
