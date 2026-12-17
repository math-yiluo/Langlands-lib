import Langlands.GroupScheme.TorsorExcisionOverlap
import Langlands.GroupScheme.PresheafTorsor

/-! # The presheaf of compatible families and its restrictions -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.AlgebraicGeometry.AlgebraicSpace (fppfTopology)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.GroupScheme.FppfTorsor.Excision

variable {S : Scheme.{u}} {G : GroupScheme S} {U K D T W V : Over S} {i : K ⟶ U} {j : K ⟶ D}
    {P : Fiber G U} {B : Patch G i j}

structure Values (P : Fiber G U) (T : Over S) where
  val : ∀ {W : Over S}, (W ⟶ T) → (W ⟶ U) → (W ⟶ total P)
  liesOver : ∀ {W : Over S} (t : W ⟶ T) (a : W ⟶ U), val t a ≫ π P = a
  nat : ∀ {V W : Over S} (f : V ⟶ W) (t : W ⟶ T) (a : W ⟶ U),
    f ≫ val t a = val (f ≫ t) (f ≫ a)

lemma Values.ext {x y : Values P T} (h : ∀ {W : Over S} (t : W ⟶ T) (a : W ⟶ U),
    x.val t a = y.val t a) : x = y := by
  cases x; cases y; congr; funext W t a; exact h t a

def Values.res (x : Values P T) (t : W ⟶ T) : Values P W where
  val f a := x.val (f ≫ t) a
  liesOver _ _ := x.liesOver _ _
  nat f g a := by rw [x.nat, Category.assoc]

abbrev Values.eval (x : Values P T) (a : T ⟶ U) := x.val (𝟙 T) a

lemma Values.eval_nat (x : Values P T) (a : T ⟶ U) (t : W ⟶ T) :
    t ≫ x.eval a = x.val t (t ≫ a) := by rw [eval, x.nat, Category.comp_id]

lemma Values.eval_res (x : Values P T) (t : W ⟶ T) (a : W ⟶ U) :
    (x.res t).eval a = x.val t a := by simp [res, eval]

@[ext] structure Family (B : Patch G i j) (T : Over S) where
  p : Values B.P T
  q : Values B.Q T
  rel : ∀ {W : Over S} (t : W ⟶ T) (a : W ⟶ U) (b : W ⟶ D),
    Rel B (p.val t a) (q.val t b)

def Family.res (x : Family B T) (t : W ⟶ T) : Family B W where
  p := x.p.res t
  q := x.q.res t
  rel _ _ _ := x.rel _ _ _

def families (B : Patch G i j) : (Over S)ᵒᵖ ⥤ Type (u+1) where
  obj T := Family B T.unop
  map f := ↾fun x => x.res f.unop
  map_id := by
    intro T; ext x <;> apply Values.ext <;> intros <;> simp [Family.res, Values.res]
  map_comp := by
    intro T W V f g; ext x <;> apply Values.ext <;> intros <;> simp [Family.res, Values.res]

variable (s : Square i j)
include s

lemma Family.ext_p {x y : Family B T} (a : T ⟶ U) (h : x.p.eval a = y.p.eval a) : x = y := by
  have hp {W : Over S} (t : W ⟶ T) (c : W ⟶ U) : x.p.val t c = y.p.val t c := by
    rw [uniq s c (t ≫ a), ← x.p.eval_nat, ← y.p.eval_nat, h]
  refine Family.ext (Values.ext hp) (Values.ext ?_)
  intro W t b
  have hr := x.rel t (t ≫ a) b
  rw [hp] at hr
  exact rel_right_uniq s hr (y.rel _ _ _) (by rw [x.q.liesOver, y.q.liesOver])

lemma Family.ext_q {x y : Family B T} (b : T ⟶ D) (h : x.q.eval b = y.q.eval b) : x = y := by
  have hp {W : Over S} (t : W ⟶ T) (a : W ⟶ U) : x.p.val t a = y.p.val t a := by
    have hr := x.rel t a (t ≫ b)
    rw [← x.q.eval_nat, h, y.q.eval_nat] at hr
    exact rel_left_uniq s hr (y.rel _ _ _)
  refine Family.ext (Values.ext hp) (Values.ext ?_)
  intro W t c
  apply hom_ext (split_mem s c (t ≫ b))
  intro V f hf
  rw [x.q.nat, y.q.nat]
  rcases hf with ⟨⟨a⟩⟩ | e
  · have hr := x.rel (f ≫ t) a (f ≫ c)
    rw [hp] at hr
    exact rel_right_uniq s hr (y.rel _ _ _) (by rw [x.q.liesOver, y.q.liesOver])
  · rw [e, ← Category.assoc, ← x.q.eval_nat, ← y.q.eval_nat, h]

def fromP (p : T ⟶ total B.P) : Family B T where
  p := {
    val := fun t _ => t ≫ p
    liesOver := fun _ _ => uniq s _ _
    nat := fun _ _ _ => (Category.assoc ..).symm }
  q := {
    val := fun t b => rightPt (B := B) s (t ≫ p) b
    liesOver := fun _ _ => rightPt_π ..
    nat := fun _ _ _ => by rw [rightPt_comp, Category.assoc] }
  rel _ _ _ := rel_right s _ _

def fromQ (q : T ⟶ total B.Q) : Family B T where
  p := {
    val := fun t a => leftPt (B := B) s (t ≫ q) a
    liesOver := fun _ _ => leftPt_π ..
    nat := fun _ _ _ => by rw [leftPt_comp, Category.assoc] }
  q := {
    val := fun t c => extendPt (B := B) s (t ≫ q) c
    liesOver := fun _ _ => extendPt_π ..
    nat := fun _ _ _ => by rw [extendPt_comp, Category.assoc] }
  rel _ _ _ := rel_extend s _ _ _

lemma eval_fromP (p : T ⟶ total B.P) (a : T ⟶ U) : (fromP (B := B) s p).p.eval a = p :=
  Category.id_comp _

lemma eval_fromQ (q : T ⟶ total B.Q) {b : T ⟶ D} (e : q ≫ π B.Q = b) :
    (fromQ (B := B) s q).q.eval b = q := by
  change extendPt (B := B) s (𝟙 T ≫ q) b = q
  rw [Category.id_comp, extendPt_self s q b e]


omit s
section Sheaf

variable {C : Sieve T} (hC : C ∈ fppfTopology S T)
    (z : ∀ {W : Over S} (t : W ⟶ T), C t → Values P W)
    (hz : ∀ {W V : Over S} (t : W ⟶ T) (f : V ⟶ W) (ht : C t),
      z (f ≫ t) (C.downward_closed ht f) = (z t ht).res f)

private lemma val_congr {t t' : W ⟶ T} (h : t = t') (ht : C t) (ht' : C t') :
    z t ht = z t' ht' := by subst t'; rfl

include hC hz in
private lemma glue_value (t : W ⟶ T) (a : W ⟶ U) :
    ∃! p : W ⟶ total P, ∀ {V : Over S} (f : V ⟶ W) (hf : C (f ≫ t)),
      f ≫ p = (z (f ≫ t) hf).eval (f ≫ a) := by
  let x : Presieve.FamilyOfElements (yoneda.obj (total P)) (C.pullback t).arrows :=
    fun _ f hf => (z (f ≫ t) hf).eval (f ≫ a)
  have hx : x.Compatible := by
    rw [Presieve.compatible_iff_sieveCompatible]
    intro V X f g hf
    have hg := (C.pullback t).downward_closed hf g
    change (z ((g ≫ f) ≫ t) hg).eval ((g ≫ f) ≫ a) = g ≫ (z (f ≫ t) hf).eval (f ≫ a)
    rw [val_congr z (Category.assoc g f t) hg (C.downward_closed (show C (f ≫ t) from hf) g),
      hz, Values.eval_res, Category.assoc, Values.eval_nat]
  exact GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (yoneda.obj (total P))
    _ ((fppfTopology S).pullback_stable t hC) x hx

include hC in
lemma values_ext {x y : Values P T} (h : ∀ {W : Over S} (t : W ⟶ T), C t → x.res t = y.res t) :
    x = y := by
  apply Values.ext
  intro W t a
  apply hom_ext ((fppfTopology S).pullback_stable t hC)
  intro V f hf
  rw [x.nat, y.nat, ← x.eval_res, ← y.eval_res, h _ hf]

include hC hz in
lemma glue_values : ∃ y : Values P T, ∀ {W : Over S} (t : W ⟶ T) (ht : C t), y.res t = z t ht := by
  let p {W : Over S} (t : W ⟶ T) (a : W ⟶ U) := (glue_value hC z hz t a).exists.choose
  have hp {W V : Over S} (t : W ⟶ T) (a : W ⟶ U) (f : V ⟶ W) (hf : C (f ≫ t)) :
      f ≫ p t a = (z (f ≫ t) hf).eval (f ≫ a) := (glue_value hC z hz t a).exists.choose_spec f hf
  have hπ {W : Over S} (t : W ⟶ T) (a : W ⟶ U) : p t a ≫ π P = a := by
    apply hom_ext ((fppfTopology S).pullback_stable t hC)
    intro V f hf
    rw [← Category.assoc, hp t a f hf]; exact Values.liesOver ..
  have nat {V W : Over S} (g : V ⟶ W) (t : W ⟶ T) (a : W ⟶ U) :
      g ≫ p t a = p (g ≫ t) (g ≫ a) := by
    apply (glue_value hC z hz _ _).unique _ (hp _ _)
    intro X f hf
    have he := Category.assoc f g t
    have hf' : C ((f ≫ g) ≫ t) := by rw [he]; exact hf
    rw [← Category.assoc, hp _ _ _ hf', val_congr z he hf' hf, Category.assoc]
  refine ⟨⟨p, hπ, nat⟩, ?_⟩
  intro W t ht
  apply Values.ext
  intro V f a
  change p (f ≫ t) a = _
  have hc := C.downward_closed ht f
  have h := hp (f ≫ t) a (𝟙 _) (C.downward_closed hc _)
  rw [Category.id_comp, val_congr z (Category.id_comp _) _ hc, Category.id_comp, hz, Values.eval_res] at h
  exact h

include s in
lemma families_sheaf (B : Patch G i j) : Presheaf.IsSheaf (fppfTopology S) (families B) := by
  rw [isSheaf_iff_isSheaf_of_type]
  intro T C hC x hx
  let z {W : Over S} (t : W ⟶ T) (ht : C t) : Family B W := x t ht
  have hz {W V : Over S} (t : W ⟶ T) (f : V ⟶ W) (ht : C t) :
      z (f ≫ t) (C.downward_closed ht f) = (z t ht).res f := hx.to_sieveCompatible t f ht
  obtain ⟨p,hp⟩ := glue_values hC (fun t ht => (z t ht).p) (fun t f ht => congrArg Family.p (hz t f ht))
  obtain ⟨q,hq⟩ := glue_values hC (fun t ht => (z t ht).q) (fun t f ht => congrArg Family.q (hz t f ht))
  have hr {W : Over S} (t : W ⟶ T) (a : W ⟶ U) (b : W ⟶ D) : Rel B (p.val t a) (q.val t b) := by
    suffices q.val t b = rightPt (B := B) s (p.val t a) b by rw [this]; exact rel_right s _ _
    apply hom_ext ((fppfTopology S).pullback_stable t hC)
    intro V f hf
    rw [rightPt_comp, p.nat, q.nat, ← p.eval_res, ← q.eval_res, hp _ hf, hq _ hf]
    exact rel_right_uniq s ((z _ hf).rel _ _ _) (rel_right s _ _) (by rw [rightPt_π]; exact Values.liesOver ..)
  let y : Family B T := ⟨p,q,hr⟩
  have hy : x.IsAmalgamation y := fun _ _ ht => Family.ext (hp _ ht) (hq _ ht)
  refine ⟨y,hy,?_⟩
  intro y' hy'
  exact Family.ext (values_ext hC fun t ht => congrArg Family.p ((hy' t ht).trans (hy t ht).symm))
    (values_ext hC fun t ht => congrArg Family.q ((hy' t ht).trans (hy t ht).symm))

end Sheaf


def Values.translate (x : Values P T) (g : T ⟶ G.X) : Values P T where
  val t a := act P (t ≫ g) (x.val t a)
  liesOver _ _ := by rw [act_π, x.liesOver]
  nat f t a := by rw [← act_comp, x.nat, Category.assoc]

def Family.translate (x : Family B T) (g : T ⟶ G.X) : Family B T where
  p := x.p.translate g
  q := x.q.translate g
  rel t a b := (x.rel t a b).act (t ≫ g)

lemma Values.translate_eval (x : Values P T) (g : T ⟶ G.X) (a : T ⟶ U) :
    (x.translate g).eval a = act P g (x.eval a) := by simp [eval, translate]

lemma Values.translate_one (x : Values P T) : x.translate 1 = x := by
  apply Values.ext
  intro W t a
  simp only [translate, MonObj.comp_one, act_one]

lemma Values.translate_mul (x : Values P T) (g h : T ⟶ G.X) :
    x.translate (g * h) = (x.translate h).translate g := by
  apply Values.ext
  intro W t a
  simp only [translate, MonObj.comp_mul, act_mul]

lemma Values.translate_res (x : Values P T) (g : T ⟶ G.X) (t : W ⟶ T) :
    (x.translate g).res t = (x.res t).translate (t ≫ g) := by
  apply Values.ext
  intro V f a
  simp only [translate, res, Category.assoc]

lemma Values.diff_exists (x y : Values P T) (t : W ⟶ T) (a : W ⟶ U) :
    ∃! g, act P g (x.val t a) = y.val t a :=
  transitive P _ _ ((x.liesOver t a).trans (y.liesOver t a).symm)

def Values.diff (x y : Values P T) (t : W ⟶ T) (a : W ⟶ U) : W ⟶ G.X :=
  (x.diff_exists y t a).exists.choose

lemma Values.diff_spec (x y : Values P T) (t : W ⟶ T) (a : W ⟶ U) :
    act P (x.diff y t a) (x.val t a) = y.val t a := (x.diff_exists y t a).exists.choose_spec

lemma Values.diff_eq (x y : Values P T) (t : W ⟶ T) (a : W ⟶ U) (g : W ⟶ G.X)
    (h : act P g (x.val t a) = y.val t a) : g = x.diff y t a :=
  (x.diff_exists y t a).unique h (x.diff_spec y t a)

lemma Values.diff_nat (x y : Values P T) (f : V ⟶ W) (t : W ⟶ T) (a : W ⟶ U) :
    f ≫ x.diff y t a = x.diff y (f ≫ t) (f ≫ a) := by
  apply Values.diff_eq
  rw [← x.nat, act_comp, diff_spec, y.nat]

lemma Values.translate_iff (x y : Values P T) (g : T ⟶ G.X) : x.translate g = y ↔
    ∀ {W : Over S} (t : W ⟶ T) (a : W ⟶ U), t ≫ g = x.diff y t a := by
  constructor
  · rintro rfl W t a; exact Values.diff_eq _ _ _ _ _ rfl
  · intro h
    apply Values.ext
    intro W t a
    change act P (t ≫ g) _ = _
    rw [h t a, diff_spec]

include s
lemma Family.transitive (x y : Family B T) : ∃! g, x.translate g = y := by
  have he {W : Over S} (t : W ⟶ T) (a : W ⟶ U) (b : W ⟶ D) :
      x.p.diff y.p t a = x.q.diff y.q t b := by
    apply Values.diff_eq
    have h := (x.rel t a b).act (x.p.diff y.p t a)
    rw [Values.diff_spec] at h
    exact rel_right_uniq s h (y.rel _ _ _) (by rw [act_π, x.q.liesOver, y.q.liesOver])
  obtain ⟨g,⟨hp,hq⟩,hu⟩ := gluePair s (x.p.diff y.p) (x.q.diff y.q)
    (x.p.diff_nat y.p) (x.q.diff_nat y.q) he
  exact ⟨g, Family.ext ((Values.translate_iff _ _ _).mpr hp) ((Values.translate_iff _ _ _).mpr hq),
    fun h hh => hu h ⟨(Values.translate_iff _ _ _).mp (congrArg Family.p hh),
      (Values.translate_iff _ _ _).mp (congrArg Family.q hh)⟩⟩

def action (B : Patch G i j) : PresheafTorsor.Action G (families B) where
  act g x := Family.translate x g
  one_act _ := Family.ext (Values.translate_one _) (Values.translate_one _)
  mul_act _ _ _ := Family.ext (Values.translate_mul _ _ _) (Values.translate_mul _ _ _)
  naturality _ _ _ := Family.ext (Values.translate_res _ _ _) (Values.translate_res _ _ _)
  simplyTransitive x y := Family.transitive s x y

end Langlands.GroupScheme.FppfTorsor.Excision
