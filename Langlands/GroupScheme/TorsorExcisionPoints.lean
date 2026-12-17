import Langlands.GroupScheme.TorsorExcisionCover

/-! # Points of relative torsors on the big site -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.GroupScheme.FppfTorsor.Excision

variable {S : Scheme.{u}} {G : GroupScheme S} {U K T W : Over S}

abbrev total (P : Fiber G U) : Over S := (Over.map U.hom).obj P.X

def π (P : Fiber G U) : total P ⟶ U := Over.homMk P.X.hom rfl

abbrev base (a : T ⟶ U) : Over U.left := Over.mk a.left

def forgetBase (a : T ⟶ U) : (Over.map U.hom).obj (base a) ≅ T :=
  Over.isoMk (Iso.refl _) (by simp [base, Over.w])

def liftGroup (a : T ⟶ U) (g : T ⟶ G.X) : base a ⟶ ((baseChange U.hom).obj G).X :=
  (baseChangePointsEquiv U.hom G (base a)).symm ((forgetBase a).hom ≫ g)

@[simp, reassoc] lemma liftGroup_fst (a : T ⟶ U) (g : T ⟶ G.X) :
    (liftGroup a g).left ≫ pullback.fst G.X.hom U.hom = g.left := by
  change (baseChangePointsEquiv U.hom G (base a) (liftGroup a g)).left = _
  rw [liftGroup, MulEquiv.apply_symm_apply, Over.comp_left]
  exact Category.id_comp _

lemma liftGroup_bij (a : T ⟶ U) : Function.Bijective (liftGroup (G := G) a) :=
  (baseChangePointsEquiv U.hom G (base a)).symm.bijective.comp (show
    Function.Bijective (fun g : T ⟶ G.X => (forgetBase a).hom ≫ g) from by
      constructor
      · intro x y h; exact (cancel_epi (forgetBase a).hom).mp h
      · intro h; exact ⟨(forgetBase a).inv ≫ h, by simp⟩)

variable (P : Fiber G U)

def liftPoint (p : T ⟶ total P) {a : T ⟶ U} (h : p ≫ π P = a) : base a ⟶ P.X :=
  Over.homMk p.left (congrArg (fun f => f.left) h)

def down (a : T ⟶ U) (x : base a ⟶ P.X) : T ⟶ total P :=
  (forgetBase a).inv ≫ (Over.map U.hom).map x

@[simp] lemma down_left (a : T ⟶ U) (x : base a ⟶ P.X) : (down P a x).left = x.left :=
  Category.id_comp _

@[simp, reassoc] lemma down_π (a : T ⟶ U) (x : base a ⟶ P.X) : down P a x ≫ π P = a := by
  apply Over.OverMorphism.ext
  rw [Over.comp_left, down_left]
  exact Over.w x

@[simp] lemma down_lift (p : T ⟶ total P) {a : T ⟶ U} (h : p ≫ π P = a) :
    down P a (liftPoint P p h) = p := by
  apply Over.OverMorphism.ext
  rw [down_left]; rfl

def act (g : T ⟶ G.X) (p : T ⟶ total P) : T ⟶ total P :=
  down P (p ≫ π P) (liftGroup (p ≫ π P) g • liftPoint P p rfl)

@[simp, reassoc] lemma act_π (g : T ⟶ G.X) (p : T ⟶ total P) : act P g p ≫ π P = p ≫ π P :=
  down_π _ _ _

lemma act_left (g : T ⟶ G.X) (p : T ⟶ total P) {Z : Over U.left}
    (t : T.left ⟶ Z.left) (h : Z ⟶ ((baseChange U.hom).obj G).X) (x : Z ⟶ P.X)
    (hg : g.left = t ≫ h.left ≫ pullback.fst G.X.hom U.hom) (hp : p.left = t ≫ x.left) :
    (act P g p).left = t ≫ (h • x).left := by
  let f : base (p ≫ π P) ⟶ Z := Over.homMk t (by
    change t ≫ Z.hom = p.left ≫ P.X.hom
    rw [hp, Category.assoc, Over.w])
  have he : liftGroup (p ≫ π P) g = f ≫ h := by
    apply (baseChangePointsEquiv U.hom G _).injective
    apply Over.OverMorphism.ext
    rw [baseChangePointsEquiv_left, baseChangePointsEquiv_left, liftGroup_fst,
      Over.comp_left, Category.assoc]
    exact hg
  have hx : liftPoint P p rfl = f ≫ x := Over.OverMorphism.ext hp
  rw [act, down_left, he, hx, ← ModObj.comp_smul]
  rfl

lemma act_down (a : T ⟶ U) (g : T ⟶ G.X) (x : base a ⟶ P.X) :
    act P g (down P a x) = down P a (liftGroup a g • x) := by
  apply Over.OverMorphism.ext
  rw [act_left P g _ (𝟙 _) (liftGroup a g) x (by simp) (by simp), Category.id_comp, down_left]

lemma act_comp (t : W ⟶ T) (g : T ⟶ G.X) (p : T ⟶ total P) :
    act P (t ≫ g) (t ≫ p) = t ≫ act P g p := by
  apply Over.OverMorphism.ext
  rw [act_left P _ _ t.left (liftGroup (p ≫ π P) g) (liftPoint P p rfl) (by simp) rfl,
    Over.comp_left, act, down_left]

lemma act_one (p : T ⟶ total P) : act P 1 p = p := by
  rw [act, liftGroup, MonObj.comp_one, map_one, one_smul, down_lift]

lemma act_mul (g h : T ⟶ G.X) (p : T ⟶ total P) :
    act P (g * h) p = act P g (act P h p) := by
  conv => lhs; unfold act
  conv => rhs; arg 3; unfold act
  rw [act_down, liftGroup, MonObj.comp_mul, map_mul, mul_smul]
  rfl

lemma transitive (p q : T ⟶ total P) (e : p ≫ π P = q ≫ π P) : ∃! g, act P g p = q := by
  let x := liftPoint P p e
  let y := liftPoint P q rfl
  have iff (g : T ⟶ G.X) : act P g p = q ↔ liftGroup (q ≫ π P) g • x = y := by
    have eq : act P g p = down P (q ≫ π P) (liftGroup (q ≫ π P) g • x) := by
      rw [← act_down, down_lift]
    rw [eq]
    constructor
    · intro he
      apply Over.OverMorphism.ext
      rw [← down_left P (q ≫ π P) (liftGroup (q ≫ π P) g • x), he]; rfl
    · intro he; rw [he, down_lift]
  obtain ⟨h, hh, hu⟩ := P.simplyTransitive x y
  obtain ⟨g, hg⟩ := (liftGroup_bij (G := G) (q ≫ π P)).2 h
  exact ⟨g, (iff g).mpr (by rw [hg]; exact hh), fun k hk =>
    (liftGroup_bij _).1 ((hu _ ((iff k).mp hk)).trans hg.symm)⟩


variable {P} {Q R : Fiber G U}

abbrev push (e : P ⟶ Q) : total P ⟶ total Q := (Over.map U.hom).map e.iso.hom

@[simp, reassoc] lemma push_π (e : P ⟶ Q) : push e ≫ π Q = π P :=
  Over.OverMorphism.ext (Over.w e.iso.hom)

lemma push_comp (e : P ⟶ Q) (f : Q ⟶ R) : push (e ≫ f) = push e ≫ push f := rfl

@[simp, reassoc] lemma push_symm (e : P ⟶ Q) : push e ≫ push e.symm = 𝟙 _ :=
  (Over.map U.hom).mapIso e.iso |>.hom_inv_id

@[simp, reassoc] lemma symm_push (e : P ⟶ Q) : push e.symm ≫ push e = 𝟙 _ :=
  (Over.map U.hom).mapIso e.iso |>.inv_hom_id

lemma act_push (e : P ⟶ Q) (g : T ⟶ G.X) (p : T ⟶ total P) :
    act P g p ≫ push e = act Q g (p ≫ push e) := by
  apply Over.OverMorphism.ext
  rw [act_left Q g _ (𝟙 _) (liftGroup (p ≫ π P) g) (liftPoint P p rfl ≫ e.iso.hom)
    (by simp) (by rw [Category.id_comp]; rfl), Category.id_comp, ← e.equivariant,
    Over.comp_left, act, down_left]
  rfl

variable (P) (i : K ⟶ U)

def proj : total ((reindex G i).obj P) ⟶ total P :=
  Over.homMk (projection G i P) (by
    change pullback.fst P.X.hom i.left ≫ P.X.hom ≫ U.hom = pullback.snd P.X.hom i.left ≫ K.hom
    rw [pullback.condition_assoc, Over.w])

@[reassoc] lemma proj_π : proj P i ≫ π P = π ((reindex G i).obj P) ≫ i :=
  Over.OverMorphism.ext pullback.condition

@[reassoc] lemma push_proj {P Q : Fiber G U} (e : P ⟶ Q) :
    push ((reindex G i).map e) ≫ proj Q i = proj P i ≫ push e :=
  Over.OverMorphism.ext (reindex_map_projection G i e)

lemma proj_ext {p q : T ⟶ total ((reindex G i).obj P)} (h : p ≫ proj P i = q ≫ proj P i)
    (k : p ≫ π _ = q ≫ π _) : p = q := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · exact congrArg (fun f => f.left) h
  · exact congrArg (fun f => f.left) k

lemma proj_lift (p : T ⟶ total P) (k : T ⟶ K) (h : p ≫ π P = k ≫ i) :
    ∃ z, z ≫ proj P i = p ∧ z ≫ π _ = k := by
  let t := pullback.lift p.left k.left (show p.left ≫ P.X.hom = k.left ≫ i.left from
    congrArg (fun f => f.left) h)
  refine ⟨Over.homMk t ?_, Over.OverMorphism.ext (pullback.lift_fst _ _ _),
    Over.OverMorphism.ext (pullback.lift_snd _ _ _)⟩
  change t ≫ pullback.snd P.X.hom i.left ≫ K.hom = _
  unfold t
  rw [pullback.lift_snd_assoc, Over.w]

lemma proj_smul (Z : Over K.left) (h : Z ⟶ ((baseChange K.hom).obj G).X)
    (x : Z ⟶ ((reindex G i).obj P).X) :
    (h • x).left ≫ projection G i P =
      (baseChangePointsEquiv i.left ((baseChange U.hom).obj G) Z
      (h ≫ (groupComparison G i).inv.hom.hom) • P.pullbackPointsEquiv i.left Z x).left := by
  have ha := (P.pullback i.left).changeGroup_smul (groupComparison G i) h x
  have hb := P.pullbackPointsEquiv_smul i.left Z (h ≫ (groupComparison G i).inv.hom.hom) x
  exact (congrArg (fun y => (P.pullbackPointsEquiv i.left Z y).left) ha).trans
    (congrArg (fun f => f.left) hb)

lemma group_proj (a : T ⟶ K) (g : T ⟶ G.X) :
    g.left = 𝟙 T.left ≫ (baseChangePointsEquiv i.left ((baseChange U.hom).obj G) (base a)
      (liftGroup a g ≫ (groupComparison G i).inv.hom.hom)).left ≫ pullback.fst G.X.hom U.hom := by
  rw [Category.id_comp, baseChangePointsEquiv_left, Over.comp_left, Category.assoc, Category.assoc]
  unfold groupComparison
  rw [Descent.pullbackComparison_inv_fst, liftGroup_fst]

lemma act_proj (g : T ⟶ G.X) (z : T ⟶ total ((reindex G i).obj P)) :
    act ((reindex G i).obj P) g z ≫ proj P i = act P g (z ≫ proj P i) := by
  let a := z ≫ π ((reindex G i).obj P)
  let h := liftGroup a g
  let x := liftPoint ((reindex G i).obj P) z (a := a) rfl
  let y := P.pullbackPointsEquiv i.left (base a) x
  have hp : (z ≫ proj P i).left = 𝟙 T.left ≫ y.left := (Category.id_comp y.left).symm
  have hq := act_left P g (z ≫ proj P i) (Z := (Over.map i.left).obj (base a))
    (𝟙 T.left) _ y (group_proj i a g) hp
  rw [Category.id_comp] at hq
  apply Over.OverMorphism.ext
  rw [Over.comp_left, act, down_left]
  exact (proj_smul P i (base a) h x).trans hq.symm

end Langlands.GroupScheme.FppfTorsor.Excision
