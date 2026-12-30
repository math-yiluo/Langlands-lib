import Langlands.Ngo.Hitchin.BunReductionLifting
import Langlands.Ngo.Hitchin.PresentationFiberLifting

/-! # Extending an infinitesimal lift from the source chart -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.AlgebraicGeometry.Stacks Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open Langlands.Ngo.Hitchin.PresentationFiber

namespace Langlands.Ngo.Hitchin.BunAlong

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

/-- Two bundle maps out of an extension are determined on the original torsor. -/
private lemma cancel_along {Y : Scheme.{u}} {H G : GroupScheme Y}
    [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] {i : H ⟶ G}
    {P : FppfTorsor H} {Q R : FppfTorsor G} (a : Along i P Q) {f g : Q ⟶ R}
    (h : a.hom.left ≫ f.iso.hom.left = a.hom.left ≫ g.iso.hom.left) : f = g := by
  have h' : a.hom ≫ f.iso.hom = a.hom ≫ g.iso.hom := Over.OverMorphism.ext h
  apply FppfTorsor.Hom.ext
  apply Iso.ext
  let _ := Along.rightAction i
  apply a.twist.isTwist.hom_ext
  intro T p x
  change lift p x ≫ a.orbit ≫ f.iso.hom = lift p x ≫ a.orbit ≫ g.iso.hom
  simp only [a.lift_orbit_assoc, f.equivariant, g.equivariant, Category.assoc, h']

private def post {Y : Scheme.{u}} {H G : GroupScheme Y} {i : H ⟶ G}
    {P : FppfTorsor H} {Q R : FppfTorsor G} (a : Along i P Q) (f : Q ⟶ R) :
    Along i P R where
  hom := a.hom ≫ f.iso.hom
  equivariant h p := by
    rw [← Category.assoc, a.equivariant, f.equivariant, Category.assoc]

variable {B : Scheme.{u}} {X U S S₀ : Over B} {J K : GroupScheme X.left}

abbrev obj (X : Over B) (J : GroupScheme X.left) {V : Over B} (P : Bun X J V) :=
  (bunStackEquivalence X J V).functor.obj P

abbrev down {P R : Bun X J U} (e : obj X J P ≅ obj X J R) : P ⟶ R :=
  ArrowDescent.lower (G := J) (X := family X U) (P := obj X J P) (Q := obj X J R) e.hom

abbrev up {P R : Bun X J U} (f : P ⟶ R) : obj X J P ≅ obj X J R :=
  (bunStackEquivalence X J U).functor.mapIso ((Groupoid.isoEquivHom P R).symm f)

abbrev maps (X : Over B) {J K : GroupScheme X.left} (i : J ⟶ K) {V : Over B}
    (P : Bun X J V) (Q : Bun X K V) :=
  Along ((GroupScheme.baseChange (family X V).hom).map i) P Q

abbrev res (X : Over B) (J : GroupScheme X.left) (b : S ⟶ U) (P : Bun X J U) :=
  (Bun.restrict X J b).obj P

abbrev pr (X : Over B) (J : GroupScheme X.left) (b : S ⟶ U) (P : Bun X J U) :=
  FppfTorsor.projection J ((Over.pullback X.hom).map b) P

variable {i : J ⟶ K} {P : Bun X J U} {Q : Bun X K U}

/-- Restriction of an equivariant map, using the change of group comparison
in the bundle pseudofunctor. -/
def baseMap (a : maps X i P Q) (b : S ⟶ U) :
    maps X i (res X J b P) (res X K b Q) := by
  let t := (Over.pullback X.hom).map b
  refine (a.pullback t.left).changeGroup (groupComparison J t) (groupComparison K t)
    ((GroupScheme.baseChange (family X S).hom).map i) ?_
  rw [Iso.inv_comp_eq, ← Category.assoc,
    ← Descent.pullbackComparison_naturality (family X U).hom t.left (family X S).hom t.w i,
    Category.assoc, Iso.hom_inv_id, Category.comp_id]

@[reassoc] lemma baseMap_pr (a : maps X i P Q) (b : S ⟶ U) :
    (baseMap a b).hom.left ≫ pr X K b Q = pr X J b P ≫ a.hom.left :=
  Limits.pullback.lift_fst _ _ _

lemma familySmooth (X : Over B) (K : GroupScheme X.left) [Smooth K.X.hom] (U : Over B) :
    Smooth (familyGroup X K U).X.hom := by
  change Smooth (Limits.pullback.snd K.X.hom (family X U).hom)
  infer_instance

/-- Compare two extensions along an isomorphism of their reductions. -/
lemma compare [Smooth K.X.hom] {R : Bun X J U} {D : Bun X K U}
    (a : maps X i P Q) (b : maps X i R D) (e : obj X J P ≅ obj X J R) :
    ∃ f : obj X K Q ≅ obj X K D,
      a.hom.left ≫ (down f).iso.hom.left = (down e).iso.hom.left ≫ b.hom.left := by
  have := familySmooth X K U
  obtain ⟨f, hf⟩ := a.compare b (down e)
  exact ⟨up f, congrArg CommaMorphism.left hf⟩

section Composite

variable (q : S₀ ⟶ S) (b : S ⟶ U) (b₀ : S₀ ⟶ U) (h : q ≫ b = b₀)

/-- The projection from the restriction by `b₀` to the restriction by `b`. -/
private def project (J : GroupScheme X.left) (P : Bun X J U) :=
  (down (P := res X J b₀ P) (R := res X J q (res X J b P))
    (compIso (bunStack X J) q b b₀ h (obj X J P))).iso.hom.left ≫
      pr X J q (res X J b P)

open ArrowDescent in
private lemma reindexed_pr {Y : Scheme.{u}} (J : GroupScheme Y) (H : Over B ⥤ Over Y)
    (P : Obj J (H.obj U)) :
    und (G := J) (X := H.obj S₀)
      (compIso (Langlands.CategoryTheory.StackPullback.reindex H (classifying J))
        q b b₀ h P).hom ≫
      ArrowDescent.pr (H.map q) (ArrowDescent.res (H.map b) P) ≫
        ArrowDescent.pr (H.map b) P = ArrowDescent.pr (H.map b₀) P := by
  let c : ArrowDescent.res (H.map b₀) P ≅
      ArrowDescent.res (H.map q) (ArrowDescent.res (H.map b) P) :=
    compIso (Langlands.CategoryTheory.StackPullback.reindex H (classifying J))
      q b b₀ h P
  have hc : und c.inv ≫ ArrowDescent.pr (H.map b₀) P =
      ArrowDescent.pr (H.map q) (ArrowDescent.res (H.map b) P) ≫
        ArrowDescent.pr (H.map b) P := by
    unfold c compIso
    rw [Langlands.CategoryTheory.StackPullback.mapComp'_reindex H (classifying J) q b b₀ h]
    exact cmp_pr (H.map q) (H.map b) (H.map b₀) (by rw [← Functor.map_comp, h]) P
  change und c.hom ≫ _ = _
  rw [← hc, ← Category.assoc, ← und_comp, c.hom_inv_id]
  exact Category.id_comp _

private lemma project_pr_aux (J : GroupScheme X.left) (P : Bun X J U)
    (c : ((bunStack X J).map b₀.op.toLoc).toFunctor.obj (obj X J P) ≅
         ((bunStack X J).map q.op.toLoc).toFunctor.obj
           (((bunStack X J).map b.op.toLoc).toFunctor.obj (obj X J P)))
    (hc : ArrowDescent.und (G := J) (X := family X S₀) c.hom ≫
        pr X J q (res X J b P) ≫ pr X J b P = pr X J b₀ P) :
    ((down (P := res X J b₀ P) (R := res X J q (res X J b P)) c).iso.hom.left ≫
       pr X J q (res X J b P)) ≫ pr X J b P = pr X J b₀ P := by
  rw [Category.assoc]
  exact hc

private lemma project_pr (J : GroupScheme X.left) (P : Bun X J U) :
    project q b b₀ h J P ≫ pr X J b P = pr X J b₀ P :=
  project_pr_aux q b b₀ J P (compIso (bunStack X J) q b b₀ h (obj X J P))
    (reindexed_pr q b b₀ h J (Over.pullback X.hom) (obj X J P))

private lemma project_over (J : GroupScheme X.left) (P : Bun X J U) :
    project q b b₀ h J P ≫ (res X J b P).X.hom =
      (res X J b₀ P).X.hom ≫ ((Over.pullback X.hom).map q).left := by
  unfold project pr FppfTorsor.projection
  rw [Category.assoc, Limits.pullback.condition, ← Category.assoc]
  exact congrArg (· ≫ ((Over.pullback X.hom).map q).left) (Over.w _)

private lemma project_naturality (a : maps X i P Q) :
    (baseMap a b₀).hom.left ≫ project q b b₀ h K Q =
      project q b b₀ h J P ≫ (baseMap a b).hom.left := by
  apply Limits.pullback.hom_ext
  · change _ ≫ pr X K b Q = _ ≫ pr X K b Q
    rw [Category.assoc, project_pr, baseMap_pr, Category.assoc, baseMap_pr,
      ← Category.assoc, project_pr]
  · change _ ≫ (res X K b Q).X.hom = _ ≫ (res X K b Q).X.hom
    rw [Category.assoc, project_over, ← Category.assoc, Over.w, Category.assoc, Over.w,
      project_over]

private lemma compare_pr (J : GroupScheme X.left) (P : Bun X J U) (R : Bun X J S)
    (e : obj X J (res X J b P) ≅ obj X J R) :
    (down (P := res X J b₀ P) (R := res X J q R)
      (compIso (bunStack X J) q b b₀ h (obj X J P) ≪≫
        ((bunStack X J).map q.op.toLoc).toFunctor.mapIso e)).iso.hom.left ≫ pr X J q R =
      project q b b₀ h J P ≫ (down e).iso.hom.left := by
  let c : obj X J (res X J b₀ P) ≅ obj X J (res X J q (res X J b P)) :=
    compIso (bunStack X J) q b b₀ h (obj X J P)
  change ((down c).iso.hom.left ≫ ((Bun.restrict X J q).map (down e)).iso.hom.left) ≫ _ =
    ((down c).iso.hom.left ≫ pr X J q (res X J b P)) ≫ (down e).iso.hom.left
  rw [Category.assoc, Category.assoc]
  exact congrArg ((down c).iso.hom.left ≫ ·)
    (reindex_map_projection J ((Over.pullback X.hom).map q) (down e))

end Composite

private lemma compare_ext [Smooth K.X.hom] {P₀ : Bun X J S₀} {Q₀ : Bun X K S₀}
    (a : maps X i P₀ Q₀) (q : S₀ ⟶ S) {D : Bun X K S}
    (f g : obj X K Q₀ ≅ obj X K (res X K q D))
    (he : a.hom.left ≫ (down f).iso.hom.left ≫ pr X K q D =
      a.hom.left ≫ (down g).iso.hom.left ≫ pr X K q D) : f = g := by
  apply Iso.ext
  apply (bunStackEquivalence X K S₀).inverse.map_injective
  change down f = down g
  have := familySmooth X K S₀
  apply cancel_along a
  apply Limits.pullback.hom_ext
  · exact (Category.assoc _ _ _).trans (he.trans (Category.assoc _ _ _).symm)
  · change _ ≫ (res X K q D).X.hom = _ ≫ (res X K q D).X.hom
    simp only [Category.assoc, Over.w]

/-- With specified reductions on both bases, compatibility of the lift on `J`
implies compatibility of its extension on `K`. -/
private lemma compare_reduction [Smooth K.X.hom] (a : maps X i P Q)
    (q : S₀ ⟶ S) (b : S ⟶ U) (b₀ : S₀ ⟶ U) (h : q ≫ b = b₀)
    {R : Bun X J S} {D : Bun X K S} (d : maps X i R D)
    (e₀ : obj X K (res X K b₀ Q) ≅ obj X K (res X K q D))
    (e : obj X J (res X J b P) ≅ obj X J R)
    (he : project q b b₀ h J P ≫ (down e).iso.hom.left ≫ d.hom.left =
      (baseMap a b₀).hom.left ≫ (down e₀).iso.hom.left ≫ pr X K q D) :
    ∃ f : obj X K (res X K b Q) ≅ obj X K D,
      compIso (bunStack X K) q b b₀ h (obj X K Q) ≪≫
        ((bunStack X K).map q.op.toLoc).toFunctor.mapIso f = e₀ := by
  obtain ⟨f, hf⟩ := compare (baseMap a b) d e
  refine ⟨f, ?_⟩
  apply compare_ext (baseMap a b₀) q _ e₀
  rw [← he, compare_pr q b b₀ h K Q D f, ← Category.assoc,
    project_naturality q b b₀ h a, Category.assoc, hf]

/-- Lift a chart point by first lifting its reduction and then the source point. -/
lemma lifts {k : Type u} [Field k] (X : Over (Spec (.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom]
    {J K : GroupScheme X.left} [IsAffineHom J.X.hom] [Smooth J.X.hom]
    [IsAffineHom K.X.hom] [Smooth K.X.hom] (i : J ⟶ K)
    (hi : Smooth i.hom.hom.left) (hs : Surjective i.hom.hom.left)
    {U : Over (Spec (.of k))} {P : Bun X J U} {Q : Bun X K U} (a : maps X i P Q)
    (hP : IsSmoothSurjectivePresentation (bunStack X J) (obj X J P))
    (hl : BunReductionLiftingStatement.{u})
    (C : CommRingCat.{u}) (I : Ideal C) (hI : I ^ 2 = ⊥) (s : Spec C ⟶ Spec (.of k))
    (Y : (bunStack X K).obj (.mk (op (Over.mk s)))) :
    Lifts (bunStack X K) (obj X K Q) (quotientMap s I) Y := by
  let S := Over.mk (X := Spec (.of k)) s
  let D : Bun X K S := (bunStackEquivalence X K S).inverse.obj Y
  let q := quotientMap s I
  change Lifts (bunStack X K) (obj X K Q) q (obj X K D)
  intro b₀ e₀
  change obj X K (res X K b₀ Q) ≅ obj X K (res X K q D) at e₀
  let a₀ := post (baseMap a b₀) (down e₀)
  obtain ⟨R, d, eJ₀, hJ₀⟩ := hl X i hi hs C I hI s D (res X J b₀ P) a₀
  obtain ⟨b, hb, eJ, hJ⟩ := lifts_of_presentation hP s I hI (obj X J R) b₀ (up eJ₀)
  change obj X J (res X J b P) ≅ obj X J R at eJ
  refine ⟨b, hb, compare_reduction a q b b₀ hb d e₀ eJ ?_⟩
  have hp := compare_pr q b b₀ hb J P R eJ
  rw [hJ] at hp
  rw [← Category.assoc, ← hp, Category.assoc]
  change eJ₀.iso.hom.left ≫ pr X J q R ≫ d.hom.left = _
  exact hJ₀.trans (Category.assoc (baseMap a b₀).hom.left (down e₀).iso.hom.left _)

end Langlands.Ngo.Hitchin.BunAlong
