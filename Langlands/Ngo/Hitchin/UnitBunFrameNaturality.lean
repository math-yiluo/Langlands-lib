import Langlands.Ngo.Hitchin.UnitBunFrameComparison

/-! # Naturality of the comparison of actual isomorphisms -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits CategoryTheory.Bicategory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open Langlands.GroupScheme.FppfTorsor.ArrowDescent
open Langlands.AlgebraicGeometry.Picard
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open Langlands.CategoryTheory.StackPullback
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.UnitBun

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000

section Points
variable {Y : Scheme.{u}} {G : GroupScheme Y} {R S T U V : Over Y}

lemma split_pr (f : S ⟶ U) (h : R ⟶ S) (f' : R ⟶ U) (hf : h ≫ f = f') (P : Obj G U) :
    und (splitPull (classifying G) f h f' hf P).hom ≫ pr h (res f P) ≫ pr f P = pr f' P := by
  let i := splitPull (classifying G) f h f' hf P
  have he : i.hom ≫ cmp h f f' hf P = 𝟙 _ := i.hom_inv_id
  rw [← cmp_pr h f f' hf P, ← Category.assoc, ← und_comp, he]
  exact Category.id_comp _

/-- A point of a restricted torsor can be projected so that both it and its image
under a pulled-back morphism agree with the original points after projection. -/
lemma project_pair {P : Obj G U} {Q : Obj G T} (f : S ⟶ U) (g : S ⟶ T)
    (e : res f P ⟶ res g Q) (h : R ⟶ S) (f' : R ⟶ U) (g' : R ⟶ T)
    (hf : h ≫ f = f') (hg : h ≫ g = g') (a : V ⟶ R) (x : Pt (res f' P) a) :
    ∃ y : Pt (res f P) (a ≫ h),
      y.left ≫ pr f P = x.left ≫ pr f' P ∧
      y.left ≫ und e ≫ pr g Q = x.left ≫ und (pullHom (F := classifying G)
        (M₁ := P) (M₂ := Q) (f₁ := f) (f₂ := g) e h f' g' hf hg) ≫ pr g' Q := by
  let c := (splitPull (classifying G) f h f' hf P).hom
  refine ⟨downPt h (res f P) a (x ≫ (lower c).iso.hom), ?_, ?_⟩
  · change ((x.left ≫ und c) ≫ pr h (res f P)) ≫ pr f P = _
    rw [Category.assoc, Category.assoc, split_pr]
  · change ((x.left ≫ und c) ≫ pr h (res f P)) ≫ und e ≫ pr g Q =
      x.left ≫ und (c ≫ rmap h e ≫ cmp h g g' hg Q) ≫ pr g' Q
    rw [und_comp, und_comp, Category.assoc, Category.assoc, Category.assoc,
      Category.assoc, cmp_pr, rmap_pr_assoc]
end Points

section Comparisons
variable {C : Type*} [Category* C] (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat)
  {R S T U : C} (L : F.obj (.mk (op U))) (M : F.obj (.mk (op T)))
  (f : S ⟶ U) (g : S ⟶ T)
  (v : (F.map f.op.toLoc).toFunctor.obj L ⟶ (F.map g.op.toLoc).toFunctor.obj M)

lemma eval_iff (a : R ⟶ S) (b : R ⟶ U) (c : R ⟶ T) (hb : a ≫ f = b) (hc : a ≫ g = c)
    {N : F.obj (.mk (op R))} (y : N ⟶ (F.map b.op.toLoc).toFunctor.obj L)
    (z : N ⟶ (F.map c.op.toLoc).toFunctor.obj M) :
    z = y ≫ pullHom (F := F) (M₁ := L) (M₂ := M) (f₁ := f) (f₂ := g) v a b c hb hc ↔
    z ≫ (splitPull F g a c hc M).hom =
      (y ≫ (splitPull F f a b hb L).hom) ≫ (F.map a.op.toLoc).toFunctor.map v := by
  let i := splitPull F g a c hc M
  change z = y ≫ (splitPull F f a b hb L).hom ≫ (F.map a.op.toLoc).toFunctor.map v ≫ i.inv ↔ _
  rw [← cancel_mono i.hom, Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, Category.assoc]

lemma pullHom_congr {a a' : R ⟶ S} {b : R ⟶ U} {c : R ⟶ T} (ha : a = a')
    (hb : a ≫ f = b) (hc : a ≫ g = c) (hb' : a' ≫ f = b) (hc' : a' ≫ g = c) :
    pullHom (F := F) (M₁ := L) (M₂ := M) (f₁ := f) (f₂ := g) v a b c hb hc =
      pullHom (F := F) (M₁ := L) (M₂ := M) (f₁ := f) (f₂ := g) v a' b c hb' hc' := by
  subst a'
  rfl
end Comparisons

local notation "𝓕" => PicardGroupoid.pseudofunctor
variable {B : Scheme.{u}} {X Z : Over B} {p : Z ⟶ X}
  {J : CommGroupScheme X.left} {E : UnitRestriction p.left J}
  {R S T U : Over B} {V : Over X.left}
  {L : line Z U} {M : line Z T} {P : bundle (X := X) J U} {Q : bundle (X := X) J T}

lemma leg_comp_eq (p : Z ⟶ X) (f : S ⟶ U) (a : V ⟶ family X S) (b : V ⟶ family X U)
    (hb : a ≫ baseMap X f = b) : leg p a ≫ upMap Z f = leg p b := by
  subst b
  exact leg_comp p f a

abbrev lineHom {Z : Over B} (L : line Z U) (M : line Z T) (f : S ⟶ U) (g : S ⟶ T) :=
  (pb (upMap Z f)).obj L ⟶ (pb (upMap Z g)).obj M

abbrev torsorHom {X : Over B} {J : CommGroupScheme X.left} (P : bundle (X := X) J U)
    (Q : bundle (X := X) J T) (f : S ⟶ U) (g : S ⟶ T) :=
  res (baseMap X f) P ⟶ res (baseMap X g) Q

namespace Framing
variable (m : Framing p E L P) (n : Framing p E M Q) (f : S ⟶ U) (g : S ⟶ T)
  (v : lineHom L M f g) (e : torsorHom P Q f g)

/-- Characterization on tests, allowing arbitrary names for the two composites. -/
def Compatible : Prop :=
  ∀ {V : Over X.left} (a : V ⟶ family X S) (b : V ⟶ family X U) (c : V ⟶ family X T)
    (hb : a ≫ baseMap X f = b) (hc : a ≫ baseMap X g = c)
    (x : Pt (res (baseMap X f) P) a) (y : Pt P b) (z : Pt Q c),
    x.left ≫ pr (baseMap X f) P = y.left → x.left ≫ und e ≫ pr (baseMap X g) Q = z.left →
    n.eval c z = m.eval b y ≫ pullHom (F := 𝓕) (M₁ := L) (M₂ := M) (f₁ := upMap Z f)
      (f₂ := upMap Z g) v (leg p a) (leg p b) (leg p c)
      (leg_comp_eq p f a b hb) (leg_comp_eq p g a c hc)

lemma compatible_iff : m.Compatible n f g v e ↔ ∀ {V : Over X.left} (a : V ⟶ family X S)
    (x : Pt (res (baseMap X f) P) a),
    (n.restrict g).eval a (x ≫ (lower e).iso.hom) =
      (m.restrict f).eval a x ≫ (pb (leg p a)).map v := by
  constructor
  · intro h V a x
    have eq := h a _ _ rfl rfl x (downPt (baseMap X f) P a x)
      (downPt (baseMap X g) Q a (x ≫ (lower e).iso.hom)) rfl (Category.assoc _ _ _).symm
    change n.restrictEval g a _ = m.restrictEval f a x ≫ _
    rw [restrictEval_apply, restrictEval_apply]
    exact (eval_iff 𝓕 L M (upMap Z f) (upMap Z g) v (leg p a) _ _ (leg_comp p f a)
      (leg_comp p g a) _ _).mp eq
  · intro h V a b c hb hc x y z hy hz
    subst b c
    have ey : y = downPt (baseMap X f) P a x := Over.OverMorphism.ext hy.symm
    have ez : z = downPt (baseMap X g) Q a (x ≫ (lower e).iso.hom) :=
      Over.OverMorphism.ext (hz.symm.trans (Category.assoc _ _ _).symm)
    subst y z
    apply (eval_iff 𝓕 L M (upMap Z f) (upMap Z g) v (leg p a) _ _ (leg_comp p f a)
      (leg_comp p g a) _ _).mpr
    specialize h a x
    change n.restrictEval g a _ = m.restrictEval f a x ≫ _ at h
    rw [restrictEval_apply, restrictEval_apply] at h
    exact h

lemma compatible_pull (d : m.Compatible n f g v e) (h : R ⟶ S) (f' : R ⟶ U) (g' : R ⟶ T)
    (hf : h ≫ f = f') (hg : h ≫ g = g') :
    m.Compatible n f' g'
      (pullHom (F := PicardGroupoid.relative Z.hom) (M₁ := L) (M₂ := M) (f₁ := f)
        (f₂ := g) v h f' g' hf hg)
      (pullHom (F := bunStack X J.toGrp) (M₁ := P) (M₂ := Q) (f₁ := f) (f₂ := g)
        e h f' g' hf hg) := by
  have ehf : baseMap X h ≫ baseMap X f = baseMap X f' := by
    rw [← Functor.map_comp, hf]
  have ehg : baseMap X h ≫ baseMap X g = baseMap X g' := by
    rw [← Functor.map_comp, hg]
  have up := pullHom_reindex (relativeSpace Z.hom) 𝓕 (M₁ := L) (M₂ := M)
    (f₁ := f) (f₂ := g) v h f' g' hf hg
  have down := pullHom_reindex (Over.pullback X.hom) (classifying J.toGrp) (M₁ := P) (M₂ := Q)
    (f₁ := f) (f₂ := g) e h f' g' hf hg
  unfold PicardGroupoid.relative bunStack
  rw [up, down]
  intro V a b c hb hc x y z hy hz
  obtain ⟨w, hw, hw'⟩ := project_pair (P := P) (Q := Q) (baseMap X f) (baseMap X g) e
    (baseMap X h) (baseMap X f') (baseMap X g') ehf ehg a x
  have hb' : (a ≫ baseMap X h) ≫ baseMap X f = b := by rw [Category.assoc, ehf, hb]
  have hc' : (a ≫ baseMap X h) ≫ baseMap X g = c := by rw [Category.assoc, ehg, hc]
  rw [d _ _ _ hb' hc' w y z (hw.trans hy) (hw'.trans hz), pullHom_pullHom]
  exact congrArg (m.eval b y ≫ ·) (pullHom_congr 𝓕 L M (upMap Z f) (upMap Z g) v
    (leg_comp p h a).symm _ _ _ _)

variable (A : ∀ S : Over B, UnitTorsorEquivalence (E.baseChange (unitFamilySquare p S)))
  (D : GmFrameEquivalence.{u})

/-- The equivalence on arrows on the common parameter scheme. -/
def arrows : lineHom L M f g ≃ torsorHom P Q f g :=
  (m.restrict f).homEquiv (n.restrict g) (A S) D

lemma arrows_compatible (w : lineHom L M f g) :
    m.Compatible n f g w (m.arrows n f g A D w) :=
  (m.compatible_iff n f g w _).mpr fun a x =>
    (m.restrict f).homEquiv_apply (n.restrict g) (A S) D w a x

lemma arrows_eq (w : lineHom L M f g) (d : torsorHom P Q f g)
    (hd : m.Compatible n f g w d) : m.arrows n f g A D w = d := by
  refine (n.restrict g).ext (e := m.arrows n f g A D w) (d := d) ?_
  intro V a x
  exact ((m.restrict f).homEquiv_apply (n.restrict g) (A S) D w a x).trans
    (((m.compatible_iff n f g w d).mp hd a x).symm)

lemma arrows_natural (w : lineHom L M f g) (h : R ⟶ S) (f' : R ⟶ U) (g' : R ⟶ T)
    (hf : h ≫ f = f') (hg : h ≫ g = g') :
    m.arrows n f' g' A D (pullHom (F := PicardGroupoid.relative Z.hom) (M₁ := L) (M₂ := M)
      (f₁ := f) (f₂ := g) w h f' g' hf hg) =
    pullHom (F := bunStack X J.toGrp) (M₁ := P) (M₂ := Q) (f₁ := f) (f₂ := g)
      (m.arrows n f g A D w) h f' g' hf hg := by
  exact m.arrows_eq n f' g' A D _ _
    (m.compatible_pull n f g w (m.arrows n f g A D w)
      (m.arrows_compatible n f g A D w) h f' g' hf hg)

end Framing
end Langlands.Ngo.Hitchin.UnitBun
