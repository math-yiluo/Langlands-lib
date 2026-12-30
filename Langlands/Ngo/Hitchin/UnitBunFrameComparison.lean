import Langlands.Ngo.Hitchin.UnitBunFrames

/-! # Comparison of torsor morphisms via frames -/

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

section Coherence
open Langlands.StackComposite
variable {C : Type*} [Category* C] (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat)
  {X Y Z W A : C}

/-- The isomorphism from a single pullback to two successive pullbacks. -/
def splitPull (x : Y ⟶ X) (g : Z ⟶ Y) (gx : Z ⟶ X) (e : g ≫ x = gx)
    (M : F.obj (.mk (op X))) : (F.map gx.op.toLoc).toFunctor.obj M ≅
      (F.map g.op.toLoc).toFunctor.obj ((F.map x.op.toLoc).toFunctor.obj M) :=
  (Cat.Hom.toNatIso (F.mapComp' x.op.toLoc g.op.toLoc gx.op.toLoc (toLoc_comp e))).app M

lemma splitPull_natural (x : Y ⟶ X) (g : Z ⟶ Y) (h : W ⟶ Z) (gx : Z ⟶ X)
    (hg : W ⟶ Y) (hgx : W ⟶ X) (e₁ : g ≫ x = gx) (e₂ : h ≫ g = hg) (e₃ : h ≫ gx = hgx)
    (e₄ : hg ≫ x = hgx) (M : F.obj (.mk (op X))) :
    (F.map h.op.toLoc).toFunctor.map (splitPull F x g gx e₁ M).hom ≫
      (splitPull F g h hg e₂ ((F.map x.op.toLoc).toFunctor.obj M)).inv =
    (splitPull F gx h hgx e₃ M).inv ≫ (splitPull F x hg hgx e₄ M).hom := by
  have hc : (splitPull F gx h hgx e₃ M).hom ≫
      (F.map h.op.toLoc).toFunctor.map (splitPull F x g gx e₁ M).hom =
      (splitPull F x hg hgx e₄ M).hom ≫
        (splitPull F g h hg e₂ ((F.map x.op.toLoc).toFunctor.obj M)).hom :=
    mapComp'_hom_comp_map_mapComp'_hom (F := F) x g h gx hg hgx e₁ e₂ e₃ M
  rw [← cancel_epi (splitPull F gx h hgx e₃ M).hom, ← Category.assoc, hc,
    Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]

lemma pullHom_split (x : Y ⟶ X) (g : Z ⟶ Y) (h : W ⟶ Z) (gx : Z ⟶ X)
    (hg : W ⟶ Y) (hgx : W ⟶ X) (e₁ : g ≫ x = gx) (e₂ : h ≫ g = hg) (e₃ : h ≫ gx = hgx)
    (e₄ : hg ≫ x = hgx) (M : F.obj (.mk (op X))) (N : F.obj (.mk (op A)))
    (z : Z ⟶ A) (hz : W ⟶ A) (e : h ≫ z = hz)
    (φ : (F.map z.op.toLoc).toFunctor.obj N ⟶ (F.map gx.op.toLoc).toFunctor.obj M) :
    pullHom (F := F) (φ ≫ (splitPull F x g gx e₁ M).hom) h hz hg e e₂ =
      pullHom (F := F) φ h hz hgx e e₃ ≫ (splitPull F x hg hgx e₄ M).hom := by
  simp only [pullHom, Functor.map_comp, Category.assoc]
  exact congrArg (fun t => (splitPull F z h hz e N).hom ≫ (F.map h.op.toLoc).toFunctor.map φ ≫ t)
    (splitPull_natural F x g h gx hg hgx e₁ e₂ e₃ e₄ M)
end Coherence

section Points
variable {Y : Scheme.{u}} {G : GroupScheme Y} {R S T V W : Over Y}

def downPt (f : S ⟶ T) (P : Obj G T) (a : V ⟶ S) : Pt (res f P) a ≃ Pt P (a ≫ f) :=
  (tor P).pullbackPointsEquiv f.left (Over.mk a.left)

lemma downPt_left (f : S ⟶ T) (P : Obj G T) (a : V ⟶ S) (x : Pt (res f P) a) :
    (downPt f P a x).left = x.left ≫ pr f P := rfl

lemma downPt_natural (f : S ⟶ T) (P : Obj G T) {a : V ⟶ S} {b : W ⟶ S} (i : W ⟶ V)
    (h : i ≫ a = b) (h' : i ≫ a ≫ f = b ≫ f) (x : Pt (res f P) a) :
    downPt f P b (testArrow i h ≫ x) = testArrow i h' ≫ downPt f P a x := by
  apply Over.OverMorphism.ext
  simp only [downPt_left, Over.comp_left, testArrow, Over.homMk_left, Category.assoc]

lemma downPt_scalar (f : S ⟶ T) (P : Obj G T) (a : V ⟶ S) (g : V ⟶ G.X)
    (x : Pt (res f P) a) : downPt f P a (groupPt G a g • x) =
      groupPt G (a ≫ f) g • downPt f P a x := by
  change (tor P).pullbackPointsEquiv f.left (Over.mk a.left)
    (groupPt G a g • (show _ ⟶ (((tor P).pullback f.left).changeGroup
      (groupComparison G f)).X from x)) = _
  rw [changeGroup_smul, pullbackPointsEquiv_smul]
  congr 1
  apply group_ext
  simp only [Over.comp_left, baseChangePointsEquiv_left, Category.assoc,
    groupComparison, Descent.pullbackComparison_inv_fst, groupPt_left]
  exact (groupPt_left (a ≫ f) g).symm
end Points

local notation "𝓕" => PicardGroupoid.pseudofunctor
variable {B : Scheme.{u}} {X Z : Over B} {p : Z ⟶ X}
  {J : CommGroupScheme X.left} {E : UnitRestriction p.left J}
  {S T : Over B} {V W : Over X.left}
  {L M : line Z T} {P Q : bundle (X := X) J T}

namespace Framing

variable (m : Framing p E L P) (n : Framing p E M Q)

def restrictEval (f : S ⟶ T) (a : V ⟶ family X S) :
    Pt (res (baseMap X f) P) a ≃ Frame p ((pb (upMap Z f)).obj L) a :=
  ((downPt (baseMap X f) P a).trans (m.eval (a ≫ baseMap X f))).trans
    (Iso.homCongr (Iso.refl _) (splitPull 𝓕 (upMap Z f) (leg p a) _ (leg_comp p f a) L))

lemma restrictEval_apply (f : S ⟶ T) (a : V ⟶ family X S) (x : Pt (res (baseMap X f) P) a) :
    m.restrictEval f a x = m.eval (a ≫ baseMap X f) (downPt (baseMap X f) P a x) ≫
      (splitPull 𝓕 (upMap Z f) (leg p a) _ (leg_comp p f a) L).hom := by
  simp only [restrictEval, Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_inv, Category.id_comp]

/-- Restrict a framing in the parameter. The source of the frame is unchanged. -/
def restrict (f : S ⟶ T) : Framing p E ((pb (upMap Z f)).obj L) (res (baseMap X f) P) where
  eval := m.restrictEval f
  natural := by
    intro V W a b i h x
    have h' : i ≫ a ≫ baseMap X f = b ≫ baseMap X f := by rw [← Category.assoc, h]
    rw [restrictEval_apply, restrictEval_apply, downPt_natural _ _ _ h h', m.natural]
    exact (pullHom_split 𝓕 (upMap Z f) (leg p a) (testMap p i) _ (leg p b) _
      (leg_comp p f a) (leg_natural p i a b h) (leg_natural p i _ _ h') (leg_comp p f b)
      L (trivial Z.left) (above p V) (above p W) (relativeSpace_map_snd _ _) _).symm
  scalar := by
    intro V a g x
    rw [restrictEval_apply, restrictEval_apply, downPt_scalar, m.scalar, Category.assoc]

/-- Apply the line bundle map to the frame representing a point. -/
def send (v : L ⟶ M) (a : V ⟶ family X T) (x : Pt P a) : Pt Q a :=
  (n.eval a).symm (m.eval a x ≫ (pb (leg p a)).map v)

lemma eval_send (v : L ⟶ M) (a : V ⟶ family X T) (x : Pt P a) :
    n.eval a (m.send n v a x) = m.eval a x ≫ (pb (leg p a)).map v :=
  (n.eval a).apply_symm_apply _

lemma send_natural (v : L ⟶ M) {a : V ⟶ family X T} {b : W ⟶ family X T}
    (i : W ⟶ V) (h : i ≫ a = b) (x : Pt P a) :
    m.send n v b (testArrow i h ≫ x) = testArrow i h ≫ m.send n v a x := by
  apply (n.eval b).injective
  rw [eval_send, m.natural, n.natural, eval_send,
    GmFrame.pullHom_comp (F := 𝓕) _ _ (testMap p i) (above p W) (leg p b) (leg p b)
      (relativeSpace_map_snd _ _) (leg_natural p i a b h) (leg_natural p i a b h)]
  congr 1
  exact (GmFrame.pullHom_map (F := 𝓕) v (leg p a) (testMap p i) (leg p b)
    (leg_natural p i a b h)).symm

lemma send_scalar (v : L ⟶ M) (a : V ⟶ family X T) (g : V ⟶ J.X) (x : Pt P a) :
    m.send n v a (groupPt J.toGrp a g • x) = groupPt J.toGrp a g • m.send n v a x := by
  apply (n.eval a).injective
  rw [eval_send, m.scalar, n.scalar, eval_send, Category.assoc]

def sendMap (v : L ⟶ M) : (tor P).X ⟶ (tor Q).X :=
  m.send n v (arrow (family X T) (tor P).X) (𝟙 (tor P).X)

lemma sendMap_apply (v : L ⟶ M) (a : V ⟶ family X T) (x : Pt P a) :
    x ≫ m.sendMap n v = m.send n v a x := by
  let i : V ⟶ test (family X T) (tor P).X := Over.homMk x.left (by
    change x.left ≫ (tor P).X.hom ≫ (family X T).hom = V.hom
    rw [← Category.assoc, Over.w]; exact Over.w a)
  have h : i ≫ arrow (family X T) (tor P).X = a := Over.OverMorphism.ext (Over.w x)
  have e := m.send_natural n v i h (𝟙 (tor P).X)
  erw [Category.comp_id] at e
  exact e.symm

def sendEquivariant (v : L ⟶ M) : (tor P).EquivariantMap (tor Q).X where
  hom := m.sendMap n v
  equivariant := by
    intro U g x
    let a := arrow (family X T) U
    obtain ⟨k, rfl⟩ := (groupPt J.toGrp a).surjective g
    rw [sendMap_apply m n v a, sendMap_apply m n v a, send_scalar]

/-- The arrow recovered from the natural, equivariant family of maps on points. -/
def lift (v : L ⟶ M) : P ⟶ Q := ULift.up ((m.sendEquivariant n v).toHom (Q := tor Q))

lemma lift_apply (v : L ⟶ M) (a : V ⟶ family X T) (x : Pt P a) :
    n.eval a (x ≫ (lower (m.lift n v)).iso.hom) = m.eval a x ≫ (pb (leg p a)).map v := by
  change n.eval a (x ≫ m.sendMap n v) = _
  rw [sendMap_apply, eval_send]

lemma ext {e d : P ⟶ Q}
    (h : ∀ {V : Over X.left} (a : V ⟶ family X T) (x : Pt P a),
      n.eval a (x ≫ (lower e).iso.hom) = n.eval a (x ≫ (lower d).iso.hom)) : e = d := by
  let a := arrow (family X T) (tor P).X
  have he := (n.eval a).injective (h a (𝟙 (tor P).X))
  erw [Category.id_comp, Category.id_comp] at he
  exact ULift.ext (FppfTorsor.Hom.ext (Iso.ext he))

variable (A : UnitTorsorEquivalence (E.baseChange (unitFamilySquare p T)))
  (D : GmFrameEquivalence.{u})

/-- Use the fully faithful realization between the two canonical framed objects. -/
def homEquiv : (L ⟶ M) ≃ (P ⟶ Q) :=
  (realize p E A D).fullyFaithfulFunctor.homEquiv.trans
    (Iso.homCongr (asIso (m.lift (canonical p E A D L) (𝟙 L))).symm
      (asIso ((canonical p E A D M).lift n (𝟙 M))))

lemma homEquiv_apply (v : L ⟶ M) (a : V ⟶ family X T) (x : Pt P a) :
    n.eval a (x ≫ (lower (m.homEquiv n A D v)).iso.hom) =
      m.eval a x ≫ (pb (leg p a)).map v := by
  change n.eval a (x ≫ (lower (m.lift (canonical p E A D L) (𝟙 L))).iso.hom ≫
    (lower ((realize p E A D).functor.map v)).iso.hom ≫
    (lower ((canonical p E A D M).lift n (𝟙 M))).iso.hom) = _
  rw [← Category.assoc, ← Category.assoc, lift_apply, canonical_map, lift_apply,
    (pb (leg p a)).map_id, (pb (leg p a)).map_id, Category.comp_id, Category.comp_id]

/-- Transport the framing by an isomorphism in the torsor groupoid. -/
def transport (e : Q ⟶ P) : Framing p E L Q where
  eval a := (Iso.homCongr (Iso.refl _) (lower e).iso).trans (m.eval a)
  natural := by
    intro V W a b i h x
    simp only [Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_inv, Category.id_comp,
      Category.assoc, m.natural]
  scalar := by
    intro V a g x
    simp only [Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_inv, Category.id_comp,
      (lower e).equivariant, m.scalar]

end Framing
end Langlands.Ngo.Hitchin.UnitBun
