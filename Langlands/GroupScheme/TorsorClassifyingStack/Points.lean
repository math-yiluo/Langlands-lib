import Langlands.GroupScheme.TorsorPseudofunctor

/-! # Points and comparison morphisms in the classifying pseudofunctor -/

noncomputable section
universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Bicategory AlgebraicGeometry Opposite
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open scoped CategoryTheory.MonObj CategoryTheory.Obj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.GroupScheme.FppfTorsor.Stack

variable {S : Scheme.{u}} {G : GroupScheme S} {X Y Z T : Over S}

abbrev Obj (G : GroupScheme S) (X : Over S) := (classifying G).obj (.mk (op X))

abbrev up (P : Fiber G X) : Obj G X := P

abbrev forgetObj (P : Obj G X) : Fiber G X := P

abbrev down {P Q : Obj G X} (a : P ⟶ Q) : forgetObj P ⟶ forgetObj Q :=
  ULift.down a

abbrev cmp (_P : Fiber G X) (f : Y ⟶ X) (g : Z ⟶ Y) (q : Z ⟶ X) (w : g ≫ f = q) :=
  (classifying G).mapComp' f.op.toLoc g.op.toLoc q.op.toLoc
    (by subst q; rfl)

@[reassoc] lemma cmp_inv (P : Fiber G X) (f : Y ⟶ X) (g : Z ⟶ Y) (q : Z ⟶ X)
    (w : g ≫ f = q) :
    (down ((cmp P f g q w).inv.toNatTrans.app (up P))).iso.hom.left ≫ projection G q P =
      projection G g ((reindex G f).obj P) ≫ projection G f P := by
  subst q
  exact reindexComp_projection G g f P

@[reassoc] lemma cmp_hom (P : Fiber G X) (f : Y ⟶ X) (g : Z ⟶ Y) (q : Z ⟶ X)
    (w : g ≫ f = q) :
    (down ((cmp P f g q w).hom.toNatTrans.app (up P))).iso.hom.left ≫
      projection G g ((reindex G f).obj P) ≫ projection G f P = projection G q P := by
  rw [← cmp_inv P f g q w, ← Category.assoc]
  have he := Cat.Hom₂.comp_app (cmp P f g q w).hom (cmp P f g q w).inv (up P)
  rw [Iso.hom_inv_id] at he
  have h := congrArg (fun a => (down a).iso.hom.left) he.symm
  exact (congrArg (fun a => a ≫ projection G q P) h).trans (Category.id_comp _)

abbrev Sec (P : Fiber G X) := Over.mk (𝟙 X.left) ⟶ P.X

abbrev Pt (P : Fiber G X) (a : Y ⟶ X) := Over.mk a.left ⟶ P.X

def secEquiv (P : Fiber G X) (a : Y ⟶ X) : Sec ((reindex G a).obj P) ≃ Pt P a where
  toFun x := Over.homMk (x.left ≫ projection G a P) (by
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    change (x.left ≫ ((reindex G a).obj P).X.hom) ≫ a.left = _
    rw [Over.w]; exact Category.id_comp _)
  invFun x := Over.homMk (pullback.lift x.left (𝟙 _) (by rw [Over.w, Category.id_comp]; rfl))
    (pullback.lift_snd _ _ _)
  left_inv x := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · exact pullback.lift_fst _ _ _
    · exact (Over.w _).trans (Over.w _).symm
  right_inv x := Over.OverMorphism.ext (pullback.lift_fst _ _ _)

@[reassoc] lemma secEquiv_proj (P : Fiber G X) (a : Y ⟶ X) (x : Pt P a) :
    ((secEquiv P a).symm x).left ≫ projection G a P = x.left := pullback.lift_fst _ _ _

def send {P : Fiber G X} {Q : Fiber G Y} (a : Z ⟶ X) (b : Z ⟶ Y)
    (e : (reindex G a).obj P ⟶ (reindex G b).obj Q) (x : Pt P a) : Pt Q b :=
  secEquiv Q b ((secEquiv P a).symm x ≫ e.iso.hom)

lemma send_left {P : Fiber G X} {Q : Fiber G Y} (a : Z ⟶ X) (b : Z ⟶ Y)
    (e : (reindex G a).obj P ⟶ (reindex G b).obj Q) (x : Pt P a) :
    (send a b e x).left = ((secEquiv P a).symm x).left ≫ e.iso.hom.left ≫ projection G b Q :=
  Category.assoc _ _ _

abbrev pre {P : Fiber G X} (a : Z ⟶ X) (t : T ⟶ Z) (x : Pt P a) : Pt P (t ≫ a) :=
  (Over.homMk t.left rfl : Over.mk (t ≫ a).left ⟶ Over.mk a.left) ≫ x

lemma pre_proj {P : Fiber G X} (a : Z ⟶ X) (x : Pt P a) (t : T ⟶ Z) :
    ((secEquiv P (t ≫ a)).symm (pre a t x)).left ≫
        (down ((cmp P a t _ rfl).hom.toNatTrans.app (up P))).iso.hom.left ≫
        projection G t ((reindex G a).obj P) = t.left ≫ ((secEquiv P a).symm x).left := by
  let l := (secEquiv P (t ≫ a)).symm (pre a t x)
  let d : (reindex G (t ≫ a)).obj P ⟶ (reindex G t).obj ((reindex G a).obj P) := down ((cmp P a t _ rfl).hom.toNatTrans.app (up P))
  exact show l.left ≫ d.iso.hom.left ≫ projection G t ((reindex G a).obj P) =
      t.left ≫ ((secEquiv P a).symm x).left by
    apply pullback.hom_ext
    · change (_ ≫ _ ≫ _) ≫ projection G a P = (_ ≫ _) ≫ projection G a P
      simp only [Category.assoc]
      rw [show d.iso.hom.left ≫ projection G t ((reindex G a).obj P) ≫ projection G a P = _
        from cmp_hom P a t _ rfl, secEquiv_proj P a x]
      exact secEquiv_proj P (t ≫ a) _
    · have hh : projection G t ((reindex G a).obj P) ≫ ((reindex G a).obj P).X.hom =
          ((reindex G t).obj ((reindex G a).obj P)).X.hom ≫ t.left := pullback.condition
      change (_ ≫ _ ≫ _) ≫ ((reindex G a).obj P).X.hom = (_ ≫ _) ≫ ((reindex G a).obj P).X.hom
      rw [Category.assoc, Category.assoc, hh, ← Category.assoc d.iso.hom.left, Over.w d.iso.hom,
        ← Category.assoc l.left, Over.w l, Category.assoc, Over.w ((secEquiv P a).symm x)]
      exact (Category.id_comp _).trans (Category.comp_id _).symm

lemma send_pre_aux {P : Fiber G X} {Q : Fiber G Y} (a : Z ⟶ X) (b : Z ⟶ Y)
    (m : (reindex G a).obj P ⟶ (reindex G b).obj Q) (x : Pt P a) (t : T ⟶ Z)
    (d : (reindex G (t ≫ a)).obj P ⟶ (reindex G t).obj ((reindex G a).obj P))
    (c : (reindex G t).obj ((reindex G b).obj Q) ⟶ (reindex G (t ≫ b)).obj Q)
    (hd : ((secEquiv P (t ≫ a)).symm (pre a t x)).left ≫ d.iso.hom.left ≫
      projection G t ((reindex G a).obj P) = t.left ≫ ((secEquiv P a).symm x).left)
    (hc : c.iso.hom.left ≫ projection G (t ≫ b) Q =
      projection G t ((reindex G b).obj Q) ≫ projection G b Q) :
    send (P := P) (Q := Q) (t ≫ a) (t ≫ b) (d ≫ (reindex G t).map m ≫ c) (pre a t x) =
      pre (P := Q) b t (send (P := P) (Q := Q) a b m x) := by
  apply Over.OverMorphism.ext
  let l := (secEquiv P (t ≫ a)).symm (pre a t x)
  change (l.left ≫ (d.iso.hom.left ≫ ((reindex G t).map m).iso.hom.left ≫
    c.iso.hom.left)) ≫ projection G (t ≫ b) Q =
      t.left ≫ (((secEquiv P a).symm x).left ≫ m.iso.hom.left) ≫ projection G b Q
  simp only [Category.assoc]
  have hm := reindex_map_projection_assoc G t (P := (reindex G a).obj P)
    (Q := (reindex G b).obj Q) m (projection G b Q)
  rw [hc, hm, ← Category.assoc (d.iso.hom.left), ← Category.assoc l.left]
  exact (congrArg (fun v => v ≫ m.iso.hom.left ≫ projection G b Q)
    hd).trans (Category.assoc _ _ _)

variable {I : Type (u+1)} {U : I → Over S} {f : ∀ i, U i ⟶ X}

abbrev Datum (G : GroupScheme S) {X : Over S} {I : Type (u+1)} {U : I → Over S}
    (f : ∀ i, U i ⟶ X) := (classifying G).DescentData f

abbrev obj (D : Datum G f) (i : I) : Fiber G (U i) := D.obj i

abbrev hom (D : Datum G f) {i j : I} (a : Z ⟶ U i) (b : Z ⟶ U j) (w : a ≫ f i = b ≫ f j) :
    (reindex G a).obj (obj D i) ⟶ (reindex G b).obj (obj D j) :=
  down (D.hom (b ≫ f j) a b w rfl)

section
variable {C : Type*} [Category* C] (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{u+1,u+1})
    {A B E : C}

abbrev cmpD (a : B ⟶ A) (t : E ⟶ B) (P : F.obj (.mk (op A))) :
    (F.map (t ≫ a).op.toLoc).toFunctor.obj P ⟶
    (F.map t.op.toLoc).toFunctor.obj ((F.map a.op.toLoc).toFunctor.obj P) :=
  (F.mapComp' a.op.toLoc t.op.toLoc (t ≫ a).op.toLoc rfl).hom.toNatTrans.app P

abbrev cmpC (a : B ⟶ A) (t : E ⟶ B) (P : F.obj (.mk (op A))) :
    (F.map t.op.toLoc).toFunctor.obj ((F.map a.op.toLoc).toFunctor.obj P) ⟶
    (F.map (t ≫ a).op.toLoc).toFunctor.obj P :=
  (F.mapComp' a.op.toLoc t.op.toLoc (t ≫ a).op.toLoc rfl).inv.toNatTrans.app P

end

lemma pull_formula {C : Type*} [Category* C] (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{u+1,u+1})
    {B : C} {Idx : Type (u+1)} {V : Idx → C} {p : ∀ i, V i ⟶ B} (D : F.DescentData p)
    {i j : Idx} {Z T : C} (a : Z ⟶ V i) (b : Z ⟶ V j)
    (w : a ≫ p i = b ≫ p j) (t : T ⟶ Z) :
    D.hom ((t ≫ b) ≫ p j) (t ≫ a) (t ≫ b) (by rw [Category.assoc, Category.assoc, w]) rfl =
      cmpD F a t (D.obj i) ≫
        (F.map t.op.toLoc).toFunctor.map (D.hom (b ≫ p j) a b w rfl) ≫
      cmpC F b t (D.obj j) :=
  (D.pullHom_hom t (b ≫ p j) ((t ≫ b) ≫ p j) (Category.assoc _ _ _).symm
    a b w rfl (t ≫ a) (t ≫ b) rfl rfl).symm

abbrev forward (P : Fiber G X) (a : Z ⟶ X) (t : T ⟶ Z) :
    (reindex G (t ≫ a)).obj P ⟶ (reindex G t).obj ((reindex G a).obj P) :=
  down (cmpD (classifying G) a t (up P))

abbrev backward (P : Fiber G X) (a : Z ⟶ X) (t : T ⟶ Z) :
    (reindex G t).obj ((reindex G a).obj P) ⟶ (reindex G (t ≫ a)).obj P :=
  down (cmpC (classifying G) a t (up P))

abbrev image (a : Z ⟶ X) (P : Fiber G X) : Obj G Z :=
  ((classifying G).map a.op.toLoc).toFunctor.obj (up P)

abbrev lower (P : Fiber G X) (Q : Fiber G Y) (a : Z ⟶ X) (b : Z ⟶ Y)
    (e : image a P ⟶ image b Q) :
    (reindex G a).obj P ⟶ (reindex G b).obj Q := down e

abbrev lowerD (P : Fiber G X) (a : Z ⟶ X) (t : T ⟶ Z)
    (d : image (t ≫ a) P ⟶ ((classifying G).map t.op.toLoc).toFunctor.obj (image a P)) :
    (reindex G (t ≫ a)).obj P ⟶ (reindex G t).obj ((reindex G a).obj P) := down d

abbrev lowerC (Q : Fiber G Y) (b : Z ⟶ Y) (t : T ⟶ Z)
    (c : ((classifying G).map t.op.toLoc).toFunctor.obj (image b Q) ⟶ image (t ≫ b) Q) :
    (reindex G t).obj ((reindex G b).obj Q) ⟶ (reindex G (t ≫ b)).obj Q := down c

set_option maxHeartbeats 620000 in
lemma down_pull (P : Fiber G X) (Q : Fiber G Y) (a : Z ⟶ X) (b : Z ⟶ Y) (t : T ⟶ Z)
    (e : image a P ⟶ image b Q)
    (d : image (t ≫ a) P ⟶ ((classifying G).map t.op.toLoc).toFunctor.obj (image a P))
    (c : ((classifying G).map t.op.toLoc).toFunctor.obj (image b Q) ⟶ image (t ≫ b) Q) :
    lower P Q (t ≫ a) (t ≫ b) (d ≫ ((classifying G).map t.op.toLoc).toFunctor.map e ≫ c) =
      lowerD P a t d ≫ (reindex G t).map (lower P Q a b e) ≫ lowerC Q b t c := by
  unfold lower lowerC lowerD down
  rfl

set_option maxHeartbeats 180000 in
lemma hom_pre (D : Datum G f) {i j : I} (a : Z ⟶ U i) (b : Z ⟶ U j)
    (w : a ≫ f i = b ≫ f j) (t : T ⟶ Z) :
    hom D (t ≫ a) (t ≫ b) (by rw [Category.assoc, Category.assoc, w]) =
      forward (obj D i) a t ≫ (reindex G t).map (hom D a b w) ≫ backward (obj D j) b t := by
  refine (congrArg (lower (obj D i) (obj D j) (t ≫ a) (t ≫ b))
    (pull_formula (classifying G) D a b w t)).trans ?_
  exact down_pull (obj D i) (obj D j) a b t (D.hom (b ≫ f j) a b w rfl)
    (cmpD (classifying G) a t (D.obj i)) (cmpC (classifying G) b t (D.obj j))

set_option maxHeartbeats 200000 in
lemma send_pre (D : Datum G f) {i j : I} (a : Z ⟶ U i) (b : Z ⟶ U j)
    (w : a ≫ f i = b ≫ f j) (x : Pt (obj D i) a) (t : T ⟶ Z) :
    send (P := obj D i) (Q := obj D j) (t ≫ a) (t ≫ b)
        (hom D (t ≫ a) (t ≫ b) (by rw [Category.assoc, Category.assoc, w])) (pre a t x) =
      pre (P := obj D j) b t (send (P := obj D i) (Q := obj D j) a b (hom D a b w) x) := by
  rw [hom_pre D a b w t]
  refine send_pre_aux (P := obj D i) (Q := obj D j) a b (hom D a b w) x t _ _ ?_ ?_
  · exact pre_proj (P := obj D i) a x t
  · exact cmp_inv (obj D j) b t _ rfl

lemma send_id {P : Fiber G X} (a : Z ⟶ X) (x : Pt P a) :
    send (P := P) (Q := P) a a (𝟙 _) x = x := by
  change secEquiv P a ((secEquiv P a).symm x ≫ 𝟙 _) = x
  rw [Category.comp_id, Equiv.apply_symm_apply]

lemma send_comp {P : Fiber G X} {Q : Fiber G Y} {R : Fiber G T}
    (a : Z ⟶ X) (b : Z ⟶ Y) (c : Z ⟶ T) (e : (reindex G a).obj P ⟶ (reindex G b).obj Q)
    (d : (reindex G b).obj Q ⟶ (reindex G c).obj R) (x : Pt P a) :
    send (P := Q) (Q := R) b c d (send (P := P) (Q := Q) a b e x) =
      send (P := P) (Q := R) a c (e ≫ d) x := by
  unfold send
  rw [Equiv.symm_apply_apply, Category.assoc]
  rfl

lemma hom_self (D : Datum G f) {i : I} (a : Z ⟶ U i) : hom D a a rfl = 𝟙 _ :=
  congrArg down (D.hom_self (a ≫ f i) a rfl)

set_option maxHeartbeats 240000 in
lemma down_comp (P : Fiber G X) (Q : Fiber G Y) (R : Fiber G T)
    (a : Z ⟶ X) (b : Z ⟶ Y) (c : Z ⟶ T) (e : image a P ⟶ image b Q)
    (d : image b Q ⟶ image c R) :
    lower P Q a b e ≫ lower Q R b c d = lower P R a c (e ≫ d)  := by
  unfold lower down
  rfl

set_option maxHeartbeats 150000 in
lemma hom_comp (D : Datum G f) {i j k : I} (a : Z ⟶ U i) (b : Z ⟶ U j) (c : Z ⟶ U k)
    (w : a ≫ f i = b ≫ f j) (v : b ≫ f j = c ≫ f k) :
    hom D a b w ≫ hom D b c v = hom D a c (w.trans v) := by
  have h : D.hom (b ≫ f j) a b w rfl = D.hom (c ≫ f k) a b (w.trans v) v := by
    exact congrArg (fun r : {q // a ≫ f i = q ∧ b ≫ f j = q} => D.hom r.1 a b r.2.1 r.2.2)
      (show (⟨_, w, rfl⟩ : {q // a ≫ f i = q ∧ b ≫ f j = q}) = ⟨_, w.trans v, v⟩ from
        Subtype.ext v)
  refine (down_comp (obj D i) (obj D j) (obj D k) a b c (D.hom _ a b w rfl)
    (D.hom _ b c v rfl)).trans ?_
  refine congrArg (lower (obj D i) (obj D k) a c) ?_
  exact (congrArg (fun u => u ≫ D.hom _ b c v rfl) h).trans
    (D.hom_comp (c ≫ f k) a b c (w.trans v) v rfl)

end Langlands.GroupScheme.FppfTorsor.Stack
