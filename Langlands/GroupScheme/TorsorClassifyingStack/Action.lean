import Langlands.GroupScheme.TorsorClassifyingStack.Families
import Langlands.GroupScheme.TorsorClassifyingPrestack
import Langlands.GroupScheme.RepresentedPresheafTorsor

/-! # Action and simple transitivity on compatible families -/

noncomputable section
universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

namespace Langlands.GroupScheme.FppfTorsor.Stack

variable {S : Scheme.{u}} {G : GroupScheme S} {X Y Z : Over S}
    {I : Type (u+1)} {U : I → Over S} {f : ∀ i, U i ⟶ X}
    {V W T : Over X.left}

open ArrowDescent (groupPt groupPt_left group_ext coverOn mem_coverOn coverOn_mem local_ext)

lemma secEquiv_smul (P : Fiber G X) (a : Z ⟶ X) (g : Z ⟶ G.X)
    (x : Sec ((reindex G a).obj P)) :
    secEquiv P a (groupPt G (𝟙 Z) g • x) = groupPt G a g • secEquiv P a x := by
  have hp : secEquiv P a = ArrowDescent.proj a (up P) := by
    apply Equiv.ext
    intro y
    exact Over.OverMorphism.ext (ArrowDescent.proj_left a (up P) y).symm
  rw [hp]
  exact ArrowDescent.proj_smul a (up P) g x

lemma send_smul {P : Fiber G X} {Q : Fiber G Y} (a : Z ⟶ X) (b : Z ⟶ Y)
    (e : (reindex G a).obj P ⟶ (reindex G b).obj Q) (g : Z ⟶ G.X) (x : Pt P a) :
    send (P := P) (Q := Q) a b e (groupPt G a g • x) =
      groupPt G b g • send (P := P) (Q := Q) a b e x := by
  obtain ⟨x, rfl⟩ := (secEquiv P a).surjective x
  unfold send
  rw [← secEquiv_smul, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
    e.equivariant, secEquiv_smul]

abbrev GP (G : GroupScheme S) (V : Over X.left) := V ⟶ ((baseChange X.hom).obj G).X

namespace Route

def grp (G : GroupScheme S) (r : Route f V) :
    GP (X := X) G V ≃* (Over.mk r.a.left ⟶ ((baseChange (U r.i).hom).obj G).X) :=
  (baseChangePointsEquiv X.hom G V).trans (groupPt G r.a)

@[reassoc] lemma grp_left (r : Route f V) (g : GP (X := X) G V) :
    (grp G r g).left ≫ pullback.fst G.X.hom (U r.i).hom =
      g.left ≫ pullback.fst G.X.hom X.hom := groupPt_left r.a _

lemma grp_pre (r : Route f V) (t : W ⟶ V) (g : GP (X := X) G V) :
    grp G (r.pre t) (t ≫ g) =
      (Over.homMk t.left rfl : Over.mk (r.pre t).a.left ⟶ Over.mk r.a.left) ≫ grp G r g := by
  apply group_ext (X := U r.i)
  refine (grp_left (r.pre t) (t ≫ g)).trans ?_
  change (t.left ≫ g.left) ≫ _ = (t.left ≫ (grp G r g).left) ≫ _
  rw [Category.assoc, Category.assoc, grp_left r g]

lemma transfer_smul (D : Datum G f) (r s : Route f V) (g : GP (X := X) G V) (x : Point D r) :
    transfer D r s (grp G r g • x) = grp G s g • transfer D r s x :=
  send_smul (P := obj D r.i) (Q := obj D s.i) r.a s.a (hom D r.a s.a (same r s))
    (baseChangePointsEquiv X.hom G V g) x

end Route

namespace Family

open Route
variable {D : Datum G f}

def act (g : GP (X := X) G V) (x : Family D V) : Family D V where
  val t r := grp G r (t ≫ g) • x.val t r
  compat t r s := by rw [transfer_smul, x.compat]
  natural t r l := by
    rw [Category.assoc, grp_pre, x.natural]
    exact (ModObj.comp_smul _ _ _).symm

lemma eval_act (g : GP (X := X) G V) (x : Family D V) (r : Route f V) :
    eval D r (act g x) = grp G r g • eval D r x := by
  change grp G r (𝟙 _ ≫ g) • x.val _ r = _
  rw [Category.id_comp]
  rfl

lemma map_act (g : GP (X := X) G V) (x : Family D V) (t : W ⟶ V) :
    map t (act g x) = act (t ≫ g) (map t x) := by
  apply ext
  intro T l r
  change grp G r ((l ≫ t) ≫ g) • x.val (l ≫ t) r = grp G r (l ≫ t ≫ g) • x.val (l ≫ t) r
  rw [Category.assoc]

lemma transitive_at (x y : Family D V) (r : Route f V) :
    ∃! g : GP (X := X) G V, act g x = y := by
  obtain ⟨k, hk, hu⟩ := (obj D r.i).simplyTransitive (eval D r x) (eval D r y)
  refine ⟨(grp G r).symm k, (eval D r).injective ?_, ?_⟩
  · rw [eval_act, MulEquiv.apply_symm_apply, hk]
  · intro g hg
    apply (grp G r).injective
    rw [MulEquiv.apply_symm_apply]
    exact hu _ ((eval_act g x r).symm.trans (congrArg (eval D r) hg))

lemma simplyTransitive (h : sieve f ∈ Scheme.fppfTopology X.left) (x y : Family D V) :
    ∃! g : GP (X := X) G V, act g x = y := by
  have loc {W : Over X.left} (t : W ⟶ V) (hw : sieve f W.hom) :=
    transitive_at (map t x) (map t y) (Route.choose hw)
  let d : Presieve.FamilyOfElements (yoneda.obj ((baseChange X.hom).obj G).X)
      (coverOn (X := X) (sieve f) V).arrows := fun {W} t ht =>
    (loc t ((mem_coverOn (X := X) t).mp ht)).exists.choose
  have hd {W : Over X.left} (t : W ⟶ V) (ht : coverOn (X := X) (sieve f) V t) :
      act (d t ht) (map t x) = map t y :=
    (loc t ((mem_coverOn (X := X) t).mp ht)).exists.choose_spec
  have hc : d.Compatible := by
    rw [Presieve.compatible_iff_sieveCompatible]
    intro W T t l ht
    have ht' := (coverOn (X := X) (sieve f) V).downward_closed ht l
    apply (loc (l ≫ t) ((mem_coverOn (X := X) (l ≫ t)).mp ht')).unique (hd _ ht')
    change act (l ≫ d t ht) (map (l ≫ t) x) = map (l ≫ t) y
    have hm (z : Family D V) : map (l ≫ t) z = map l (map t z) :=
      (presheaf D).map_comp_apply t.op l.op z
    rw [hm, ← map_act, hd t ht, hm]
  have hs : Presieve.IsSheaf (Scheme.fppfTopology.over X.left)
      (yoneda.obj ((baseChange X.hom).obj G).X) :=
    GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _
  obtain ⟨g, hg, _⟩ := hs _ (coverOn_mem h V) d hc
  have hg' (W : Over X.left) (t : W ⟶ V) (hw : sieve f W.hom) :
      act (t ≫ g) (map t x) = map t y := by
    have he : t ≫ g = d t ((mem_coverOn (X := X) t).mpr hw) := hg t ((mem_coverOn (X := X) t).mpr hw)
    rw [he, hd t ((mem_coverOn (X := X) t).mpr hw)]
  refine ⟨g, ?_, ?_⟩
  · apply ext
    intro W t r
    have hw : sieve f W.hom := by
      rw [← r.w]
      exact (sieve f).downward_closed (Sieve.ofArrows_mk _ _ r.i) r.a.left
    rw [← eval_map D t _ r, map_act, hg' W t hw, eval_map]
  · intro k hk
    apply local_ext h
    intro W t hw
    apply (loc t hw).unique _ (hg' W t hw)
    rw [← map_act, hk]

/-- The action on the family sheaf, with uniqueness of differences obtained by
subcanonical descent on the sieve of tests admitting a factorization. -/
def action (D : Datum G f) (h : sieve f ∈ Scheme.fppfTopology X.left) :
    PresheafTorsor.Action ((baseChange X.hom).obj G) (presheaf D) where
  act := act
  one_act x := by
    apply ext
    intro W t r
    change grp G r (t ≫ 1) • _ = _
    rw [MonObj.comp_one, map_one, one_smul]
  mul_act g k x := by
    apply ext
    intro W t r
    change grp G r (t ≫ (g * k)) • _ = grp G r (t ≫ g) • (grp G r (t ≫ k) • _)
    rw [MonObj.comp_mul, map_mul, mul_smul]
  naturality t g x := map_act g x t
  simplyTransitive := simplyTransitive h

end Family

/-- A torsor equipped with a pointwise equivariant representation of the family sheaf. -/
structure Solution (D : Datum G f) where
  P : Fiber G X
  rep : (Family.presheaf D).RepresentableBy P.X
  equivariant : ∀ {V : Over X.left} (g : V ⟶ ((baseChange X.hom).obj G).X) (x : V ⟶ P.X),
    rep.homEquiv (g • x) = Family.act g (rep.homEquiv x)

lemma solution_nonempty [IsAffineHom G.X.hom] (D : Datum G f)
    (h : sieve f ∈ Scheme.fppfTopology X.left) : Nonempty (Solution D) := by
  obtain ⟨P, ⟨R⟩, hf, hl, hs⟩ := Family.exists_representation D h
  let A := Family.action D h
  let Q : Fiber G X := {
    X := P
    action := A.representedAction R
    flat := hf
    lfp := hl
    surjective := hs
    isIso_leftSMul := A.representedAction_leftSMul_isIso R }
  exact ⟨⟨Q, R, fun g x => A.representedAction_equivariant R g x⟩⟩

end Langlands.GroupScheme.FppfTorsor.Stack
