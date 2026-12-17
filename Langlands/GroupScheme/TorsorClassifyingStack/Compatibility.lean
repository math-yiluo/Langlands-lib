import Langlands.GroupScheme.TorsorClassifyingStack.Local

/-! # Comparing the overlap isomorphisms on arbitrary test points -/

noncomputable section
universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Bicategory AlgebraicGeometry Opposite
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open scoped CategoryTheory.MonObj CategoryTheory.Obj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

namespace Langlands.GroupScheme.FppfTorsor.Stack

variable {S : Scheme.{u}} {G : GroupScheme S} {X Y Z T : Over S}
    {I : Type (u+1)} {U : I → Over S} {f : ∀ i, U i ⟶ X}
    {D : Datum G f} {V : Over X.left}

@[reassoc] lemma projection_base (a : Z ⟶ X) (P : Fiber G X) :
    projection G a P ≫ P.X.hom = ((reindex G a).obj P).X.hom ≫ a.left := pullback.condition

lemma test_proj (P : Fiber G X) (a : Z ⟶ X) (t : T ⟶ Z) (x : Pt P (t ≫ a))
    (y : T.left ⟶ ((reindex G a).obj P).X.left)
    (hy : y ≫ ((reindex G a).obj P).X.hom = t.left)
    (he : y ≫ projection G a P = x.left) :
    ((secEquiv P (t ≫ a)).symm x).left ≫ (forward P a t).iso.hom.left ≫
        projection G t ((reindex G a).obj P) = y := by
  let l := (secEquiv P (t ≫ a)).symm x
  let d := forward P a t
  apply pullback.hom_ext
  · change (_ ≫ _ ≫ _) ≫ projection G a P = y ≫ projection G a P
    simp only [Category.assoc]
    rw [show d.iso.hom.left ≫ projection G t ((reindex G a).obj P) ≫ projection G a P = _
      from cmp_hom P a t _ rfl, he, secEquiv_proj P (t ≫ a) x]
  · change (_ ≫ _ ≫ _) ≫ ((reindex G a).obj P).X.hom = y ≫ ((reindex G a).obj P).X.hom
    rw [Category.assoc, Category.assoc, projection_base t, ← Category.assoc d.iso.hom.left,
      Over.w d.iso.hom, ← Category.assoc l.left, Over.w l, hy]
    exact Category.id_comp _

lemma send_test (D : Datum G f) {i j : I} (a : Z ⟶ U i) (b : Z ⟶ U j)
    (w : a ≫ f i = b ≫ f j) (t : T ⟶ Z) (x : Pt (obj D i) (t ≫ a))
    (y : T.left ⟶ ((reindex G a).obj (obj D i)).X.left)
    (hy : y ≫ ((reindex G a).obj (obj D i)).X.hom = t.left)
    (he : y ≫ projection G a (obj D i) = x.left) :
    (send (P := obj D i) (Q := obj D j) (t ≫ a) (t ≫ b)
        (hom D (t ≫ a) (t ≫ b) (by rw [Category.assoc, Category.assoc, w])) x).left =
      y ≫ (hom D a b w).iso.hom.left ≫ projection G b (obj D j) := by
  rw [hom_pre D a b w t]
  let l := (secEquiv (obj D i) (t ≫ a)).symm x
  let d := forward (obj D i) a t
  let c := backward (obj D j) b t
  change (l.left ≫ (d.iso.hom.left ≫ ((reindex G t).map (hom D a b w)).iso.hom.left ≫
    c.iso.hom.left)) ≫ projection G (t ≫ b) (obj D j) = _
  simp only [Category.assoc]
  have hc : c.iso.hom.left ≫ projection G (t ≫ b) (obj D j) =
      projection G t ((reindex G b).obj (obj D j)) ≫ projection G b (obj D j) :=
    cmp_inv (obj D j) b t _ rfl
  rw [hc, reindex_map_projection_assoc G t (hom D a b w), ← Category.assoc d.iso.hom.left,
    ← Category.assoc l.left]
  exact congrArg (fun v => v ≫ (hom D a b w).iso.hom.left ≫ projection G b (obj D j))
    (test_proj (obj D i) a t x y hy he)

open ArrowDescent (und und_comp pr res cmp_pr rmap rmap_pr)

lemma canonical_compare {C : Type (u+1)} [Category.{u} C]
    (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{u+1,u+1}) {B : C}
    {J : Type (u+1)} {W : J → C} (p : ∀ i, W i ⟶ B)
    (P : F.obj (.mk (op B))) {A : C} {i j : J} (a : A ⟶ W i) (b : A ⟶ W j)
    (w : a ≫ p i = b ≫ p j) :
    ((F.toDescentData p).obj P).hom (b ≫ p j) a b w rfl ≫
        ArrowDescent.compare F b (p j) _ rfl P = ArrowDescent.compare F a (p i) _ w P := by
  let d := F.mapComp' (p i).op.toLoc a.op.toLoc (b ≫ p j).op.toLoc (by rw [← w]; rfl)
  let e := F.mapComp' (p j).op.toLoc b.op.toLoc (b ≫ p j).op.toLoc rfl
  change (d.inv.toNatTrans.app P ≫ e.hom.toNatTrans.app P) ≫ e.inv.toNatTrans.app P =
    d.inv.toNatTrans.app P
  rw [Category.assoc, Cat.Hom.hom_inv_id_toNatTrans_app, Category.comp_id]

abbrev canonical (f : ∀ i, U i ⟶ X) (P : Fiber G X) : Datum G f :=
  ((classifying G).toDescentData f).obj (up P)

lemma canonical_proj (P : Fiber G X) {i j : I} (a : Z ⟶ U i) (b : Z ⟶ U j)
    (w : a ≫ f i = b ≫ f j) :
    (hom (canonical f P) a b w).iso.hom.left ≫
        projection G b ((reindex G (f j)).obj P) ≫ projection G (f j) P =
      projection G a ((reindex G (f i)).obj P) ≫ projection G (f i) P := by
  have e := congrArg und (canonical_compare (classifying G) f (up P) a b w)
  rw [und_comp] at e
  refine Eq.trans ?_ (cmp_pr a (f i) (b ≫ f j) w (up P))
  rw [← e, Category.assoc, cmp_pr b (f j) _ rfl (up P)]
  rfl

namespace Solution
variable (L : Solution D)

lemma component_eval_left (r : Route f V) (x : V ⟶ L.P.X)
    (l : V.left ⟶ ((reindex G (f r.i)).obj L.P).X.left)
    (h : l ≫ ((reindex G (f r.i)).obj L.P).X.hom = r.a.left)
    (e : l ≫ projection G (f r.i) L.P = x.left) :
    l ≫ (L.component r.i).iso.hom.left = (Family.eval D r (L.rep.homEquiv x)).left :=
  congrArg Over.Hom.left (L.component_eval r x (Over.homMk l h) e)

lemma square_test {i j : I} (a : Z ⟶ U i) (b : Z ⟶ U j) (w : a ≫ f i = b ≫ f j)
    (t : (Over.map X.hom).obj V ⟶ Z) (x : V ⟶ L.P.X)
    (l : V.left ⟶ ((reindex G (f i)).obj L.P).X.left)
    (m : V.left ⟶ ((reindex G (f j)).obj L.P).X.left)
    (hl : l ≫ ((reindex G (f i)).obj L.P).X.hom = t.left ≫ a.left)
    (hm : m ≫ ((reindex G (f j)).obj L.P).X.hom = t.left ≫ b.left)
    (el : l ≫ projection G (f i) L.P = x.left) (em : m ≫ projection G (f j) L.P = x.left)
    (y : V.left ⟶ ((reindex G a).obj (obj D i)).X.left)
    (hy : y ≫ ((reindex G a).obj (obj D i)).X.hom = t.left)
    (ey : y ≫ projection G a (obj D i) = l ≫ (L.component i).iso.hom.left) :
    y ≫ (hom D a b w).iso.hom.left ≫ projection G b (obj D j) =
      m ≫ (L.component j).iso.hom.left := by
  have hw : (t ≫ a).left ≫ (f i).left = V.hom := by
    change (t.left ≫ a.left) ≫ (f i).left = V.hom
    rw [← hl, Category.assoc, ← projection_base, ← Category.assoc, el, Over.w]
  have hv : (t ≫ b).left ≫ (f j).left = V.hom := by
    change (t.left ≫ b.left) ≫ (f j).left = V.hom
    rw [← hm, Category.assoc, ← projection_base, ← Category.assoc, em, Over.w]
  let r : Route f V := ⟨i, t ≫ a, hw⟩
  let s : Route f V := ⟨j, t ≫ b, hv⟩
  let z : Family D V := L.rep.homEquiv x
  have hc : Route.transfer D r s (Family.eval D r z) = Family.eval D s z := z.compat _ r s
  refine (send_test D a b w t (Family.eval D r z) y hy
    (ey.trans (L.component_eval_left r x l hl el))).symm.trans ?_
  exact (congrArg Over.Hom.left hc).trans (L.component_eval_left s x m hm em).symm

lemma square {i j : I} (a : Z ⟶ U i) (b : Z ⟶ U j) (w : a ≫ f i = b ≫ f j) :
    ((reindex G a).map (L.component i)).iso.hom.left ≫ (hom D a b w).iso.hom.left ≫
      projection G b (obj D j) = (hom (canonical f L.P) a b w).iso.hom.left ≫
        projection G b ((reindex G (f j)).obj L.P) ≫ (L.component j).iso.hom.left := by
  let B := (reindex G (f i)).obj L.P
  let A := (reindex G a).obj B
  let V : Over X.left := Over.mk (A.X.hom ≫ (a ≫ f i).left)
  let t : (Over.map X.hom).obj V ⟶ Z := Over.homMk A.X.hom (by
    change A.X.hom ≫ Z.hom = (A.X.hom ≫ (a ≫ f i).left) ≫ X.hom
    rw [Category.assoc, Over.w])
  let l := projection G a B
  let x : V ⟶ L.P.X := Over.homMk (l ≫ projection G (f i) L.P) (by
    change (projection G a B ≫ projection G (f i) L.P) ≫ L.P.X.hom = A.X.hom ≫ a.left ≫ (f i).left
    rw [Category.assoc, projection_base, ← Category.assoc, projection_base a B, Category.assoc])
  let d := hom (canonical f L.P) a b w
  let m := d.iso.hom.left ≫ projection G b ((reindex G (f j)).obj L.P)
  refine (L.square_test a b w t x l m (projection_base a B) ?_ rfl ?_
    ((reindex G a).map (L.component i)).iso.hom.left (Over.w _)
    (reindex_map_projection G a (L.component i))).trans (Category.assoc _ _ _)
  · unfold m
    rw [Category.assoc, projection_base, ← Category.assoc]
    exact congrArg (fun g => g ≫ b.left) (Over.w d.iso.hom)
  · exact (Category.assoc _ _ _).trans (canonical_proj L.P a b w)

abbrev lifted (i : I) : (canonical f L.P).obj i ⟶ D.obj i := ULift.up (L.component i)

lemma comm {i j : I} (a : Z ⟶ U i) (b : Z ⟶ U j) (w : a ≫ f i = b ≫ f j) :
    ((classifying G).map a.op.toLoc).toFunctor.map (L.lifted i) ≫ D.hom (b ≫ f j) a b w rfl =
    (canonical f L.P).hom (b ≫ f j) a b w rfl ≫
      ((classifying G).map b.op.toLoc).toFunctor.map (L.lifted j) := by
  apply ArrowDescent.lower_injective
  apply hom_ext_projection G b (P := obj D j)
  change und (rmap a (L.lifted i) ≫ D.hom (b ≫ f j) a b w rfl) ≫ pr b (D.obj j) =
    und ((canonical f L.P).hom (b ≫ f j) a b w rfl ≫ rmap b (L.lifted j)) ≫ pr b (D.obj j)
  rw [und_comp, und_comp, Category.assoc, Category.assoc, rmap_pr b (L.lifted j)]
  exact L.square a b w

/-- The local coordinates recover the whole datum, including its overlap maps. -/
def iso : canonical f L.P ≅ D :=
  letI (i : I) : IsIso (L.lifted i) :=
    @IsGroupoid.all_isIso _ _ (classifying_isGroupoid G (.mk (op (U i)))) _ _ (L.lifted i)
  Pseudofunctor.DescentData.isoMk (fun i => asIso (L.lifted i)) (by
    intro Z q i j a b ha hb
    cases hb
    exact L.comm a b ha)

end Solution
end Langlands.GroupScheme.FppfTorsor.Stack
