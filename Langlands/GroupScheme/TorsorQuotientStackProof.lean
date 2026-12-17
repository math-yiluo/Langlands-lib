import Langlands.GroupScheme.TorsorQuotientRestriction
import Langlands.GroupScheme.TorsorClassifyingStackProof

/-! # Fppf descent for torsors with an equivariant map -/

noncomputable section
universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Bicategory AlgebraicGeometry Opposite
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open scoped CategoryTheory.MonObj CategoryTheory.Obj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000

namespace Langlands.GroupScheme.FppfTorsor.QuotientObject.Descent

open ArrowDescent (tor res lower und pr und_comp rmap rmap_pr_assoc cmp)
attribute [local instance] TwistBaseChange.action

variable {S : Scheme.{u}} {G : GroupScheme S} {Z : Over S} [ModObj G.X Z]
    {X Y T W : Over S}

abbrev Obj (G : GroupScheme S) (Z : Over S) [ModObj G.X Z] (X : Over S) :=
  (quotient G Z).obj (.mk (op X))

abbrev data (A : Obj G Z X) : Fiber G Z X := A
abbrev base (A : Obj G Z X) : ArrowDescent.Obj G X := (data A).P
abbrev down {A B : Obj G Z X} (v : A ⟶ B) : data A ⟶ data B := ULift.down v
abbrev underlying {A B : Obj G Z X} (v : A ⟶ B) : base A ⟶ base B := ULift.up (down v).e
abbrev pull (f : Y ⟶ X) (A : Obj G Z X) : Obj G Z Y :=
  ((quotient G Z).map f.op.toLoc).toFunctor.obj A

lemma underlying_injective {A B : Obj G Z X} :
    Function.Injective (underlying (A := A) (B := B)) := by
  intro v w h
  exact ULift.ext (Hom.ext (congrArg lower h))

lemma underlying_comp {A B C : Obj G Z X} (v : A ⟶ B) (w : B ⟶ C) :
    underlying (v ≫ w) = underlying v ≫ underlying w := rfl

/-- Forgetting commutes with restriction along specified composites, including
when the equations specifying the composites are not definitional. -/
lemma underlying_pullHom {A : Obj G Z X} {B : Obj G Z Y} {a : T ⟶ X} {b : T ⟶ Y}
    (v : pull a A ⟶ pull b B) (g : W ⟶ T) (ga : W ⟶ X) (gb : W ⟶ Y)
    (ha : g ≫ a = ga) (hb : g ≫ b = gb) :
    underlying (pullHom (F := quotient G Z) (M₁ := A) (M₂ := B) (f₁ := a) (f₂ := b)
      v g ga gb ha hb) =
    pullHom (F := classifying G) (M₁ := base A) (M₂ := base B) (f₁ := a) (f₂ := b)
      (underlying v) g ga gb ha hb := by
  subst ga gb
  rfl

variable {I : Type (u+1)} {U : I → Over S} {f : ∀ i, U i ⟶ X}

/-- Discard the maps into the target in a descent datum. -/
def forgetDatum (D : (quotient G Z).DescentData f) : (classifying G).DescentData f where
  obj i := base (D.obj i)
  hom _ q _ _ a b ha hb := underlying (D.hom q a b ha hb)
  pullHom_hom W Y g q q' hq i j a b ha hb ga gb hga hgb := by
    exact (underlying_pullHom (A := D.obj i) (B := D.obj j) (a := a) (b := b)
      (D.hom q a b ha hb) g ga gb hga hgb).symm.trans
      (congrArg underlying (D.pullHom_hom g q q' hq a b ha hb ga gb hga hgb))
  hom_self _ q _ a ha := congrArg underlying (D.hom_self q a ha)
  hom_comp _ q _ _ _ a b c ha hb hc := congrArg underlying (D.hom_comp q a b c ha hb hc)

abbrev canonical (f : ∀ i, U i ⟶ X) (A : Obj G Z X) := ((quotient G Z).toDescentData f).obj A
abbrev torDatum (f : ∀ i, U i ⟶ X) (P : ArrowDescent.Obj G X) :=
  ((classifying G).toDescentData f).obj P

lemma underlying_cmp (a : Y ⟶ T) (b : T ⟶ X) (q : Y ⟶ X) (h : a ≫ b = q)
    (A : Obj G Z X) :
    underlying (ArrowDescent.compare (quotient G Z) a b q h A) = cmp a b q h (base A) := by
  subst q
  rfl

lemma underlying_cmp_inv (a : Y ⟶ T) (b : T ⟶ X) (q : Y ⟶ X) (h : a ≫ b = q)
    (A : Obj G Z X) :
    underlying (((quotient G Z).mapComp' b.op.toLoc a.op.toLoc q.op.toLoc
      (by subst q; rfl)).hom.toNatTrans.app A) =
      ((classifying G).mapComp' b.op.toLoc a.op.toLoc q.op.toLoc
        (by subst q; rfl)).hom.toNatTrans.app (base A) := by
  subst q
  rfl

lemma underlying_canonical (A : Obj G Z X) {i j : I} (q : Y ⟶ X)
    (a : Y ⟶ U i) (b : Y ⟶ U j) (ha : a ≫ f i = q) (hb : b ≫ f j = q) :
    underlying ((canonical f A).hom q a b ha hb) =
      (torDatum f (base A)).hom q a b ha hb :=
  congrArg₂ (· ≫ ·) (underlying_cmp a (f i) q ha A) (underlying_cmp_inv b (f j) q hb A)

/-- Forget a compatible family of arrows between two restrictions. -/
def forgetMatching {A B : Obj G Z X} (d : canonical f A ⟶ canonical f B) :
    torDatum f (base A) ⟶ torDatum f (base B) where
  hom i := underlying (d.hom i)
  comm Y q i j a b ha hb := by
    rw [← underlying_canonical A q a b ha hb, ← underlying_canonical B q a b ha hb]
    exact congrArg underlying (d.comm q a b ha hb)

/-- The map of total spaces into the original target. -/
abbrev value (A : Obj G Z X) : (tor (base A)).X.left ⟶ Z.left :=
  (data A).a.hom.left ≫ pullback.fst Z.hom X.hom

lemma value_pull (a : Y ⟶ X) (A : Obj G Z X) :
    value (pull a A) = pr a (base A) ≫ value A := restrict_fst G Z a (data A)

lemma value_comm {A B : Obj G Z X} (v : A ⟶ B) :
    und (underlying v) ≫ value B = value A := by
  unfold value
  rw [← Category.assoc, show und (underlying v) ≫ (data B).a.hom.left = (data A).a.hom.left
    from comm_left G Z (down v)]

def overTarget {A B : Obj G Z X} (e : base A ⟶ base B) (he : und e ≫ value B = value A) :
    A ⟶ B := ULift.up (homMk G Z (A := data A) (B := data B) (lower e) he)

/-- A compatible family of torsor comparisons which respect the target
induces an isomorphism of quotient descent data. -/
def isoOfCompatible (A : Obj G Z X) (D : (quotient G Z).DescentData f)
    (e : torDatum f (base A) ⟶ forgetDatum D)
    (h : ∀ i, und (e.hom i) ≫ value (D.obj i) = pr (f i) (base A) ≫ value A) :
    canonical f A ≅ D := by
  let v (i : I) : (canonical f A).obj i ⟶ D.obj i :=
    overTarget (A := pull (f i) A) (B := D.obj i) (e.hom i) ((h i).trans (value_pull _ _).symm)
  refine Pseudofunctor.DescentData.isoMk (fun i => asIso (v i)) ?_
  intro Y q i j a b ha hb
  apply underlying_injective
  rw [underlying_comp, underlying_comp, underlying_canonical A q a b ha hb]
  exact e.comm q a b ha hb

open ArrowDescent (test arrow arrows index proj lift_left actSec groupPt local_ext)

section Arrows

variable {R : Sieve X.left} (hR : R ∈ Scheme.fppfTopology X.left)
include hR

omit [ModObj G.X Z] in
lemma value_ext {P : ArrowDescent.Obj G X} {x y : (tor P).X ⟶ (Over.pullback X.hom).obj Z}
    (h : ∀ i : index (X := X) R, pr (arrows X R i) P ≫ x.left ≫ pullback.fst Z.hom X.hom =
      pr (arrows X R i) P ≫ y.left ≫ pullback.fst Z.hom X.hom) : x = y := by
  apply local_ext hR
  intro V p hv
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · have he := congrArg (((proj (arrow X V) P).symm p).left ≫ ·) (h ⟨V, hv⟩)
    change _ ≫ pr (arrow X V) P ≫ _ = _ ≫ pr (arrow X V) P ≫ _ at he
    simp only [← Category.assoc, lift_left] at he
    exact he
  · exact (Over.w _).trans (Over.w _).symm

lemma map_bijective (A B : Obj G Z X) :
    Function.Bijective (((quotient G Z).toDescentData (arrows X R)).map :
      (A ⟶ B) → (canonical (arrows X R) A ⟶ canonical (arrows X R) B)) := by
  have he := ArrowDescent.map_bijective hR (base A) (base B)
  constructor
  · intro v w hv
    apply underlying_injective
    apply he.injective
    exact congrArg (fun d => forgetMatching (A := A) (B := B) (f := arrows X R) d) hv
  · intro d
    obtain ⟨e, he⟩ := he.surjective (forgetMatching d)
    have hi (i) : rmap (arrows X R i) e = underlying (d.hom i) :=
      congrArg (fun u => u.hom i) he
    have hv : (lower e).iso.hom ≫ (data B).a.hom = (data A).a.hom := by
      apply value_ext (P := base A) hR
      intro i
      change pr (arrows X R i) (base A) ≫ (und e ≫ (data B).a.hom.left) ≫ _ =
        pr (arrows X R i) (base A) ≫ value A
      rw [Category.assoc (und e)]
      have hh := value_comm (A := pull (arrows X R i) A) (B := pull (arrows X R i) B) (d.hom i)
      rw [value_pull, value_pull, ← hi, rmap_pr_assoc] at hh
      exact hh
    refine ⟨ULift.up (show data A ⟶ data B from ⟨lower e, hv⟩), ?_⟩
    apply Pseudofunctor.DescentData.hom_ext
    intro i
    exact underlying_injective (hi i)

end Arrows

open TwistBaseChange (point point_smul)

/-- Evaluate a section of a local torsor in the original target. -/
def output (A : Obj G Z X) (x : ArrowDescent.Sec (base A)) : X ⟶ Z :=
  (Over.homMk (𝟙 X.left) (by simp) : X ⟶ (Over.map X.hom).obj (Over.mk (𝟙 X.left))) ≫
    point X.hom Z _ (x ≫ (data A).a.hom)

lemma output_left (A : Obj G Z X) (x : ArrowDescent.Sec (base A)) :
    (output A x).left = x.left ≫ value A := by
  change 𝟙 _ ≫ (x.left ≫ (data A).a.hom.left) ≫ pullback.fst Z.hom X.hom = _
  rw [Category.id_comp, Category.assoc]

lemma output_smul (A : Obj G Z X) (x : ArrowDescent.Sec (base A)) (k : X ⟶ G.X) :
    output A (groupPt G (𝟙 X) k • x) = k • output A x := by
  unfold output
  rw [(data A).a.equivariant, point_smul X.hom G, ModObj.comp_smul]
  congr 1
  apply Over.OverMorphism.ext
  change 𝟙 _ ≫ (groupPt G (𝟙 X) k).left ≫ pullback.fst G.X.hom X.hom = k.left
  rw [Category.id_comp, ArrowDescent.groupPt_left]

section Local

variable {P : ArrowDescent.Obj G X} {R : Sieve X.left} {V : Over X.left}
    {D : (quotient G Z).DescentData (arrows X R)}
    (e : torDatum (arrows X R) P ⟶ forgetDatum D)

/-- Evaluate the local target map at a point of the descended torsor. -/
def evaluate (V : Over X.left) (hv : R V.hom) (p : V ⟶ (tor P).X) :
    V ⟶ (Over.pullback X.hom).obj Z :=
  (point X.hom Z V).symm (output (D.obj ⟨V, hv⟩)
    (actSec (e.hom ⟨V, hv⟩) ((proj (arrow X V) P).symm p)))

lemma evaluate_left (hv : R V.hom) (p : V ⟶ (tor P).X) :
    (evaluate e V hv p).left ≫ pullback.fst Z.hom X.hom =
      ((proj (arrow X V) P).symm p).left ≫ und (e.hom ⟨V, hv⟩) ≫ value (D.obj ⟨V, hv⟩) := by
  change (point X.hom Z V (evaluate e V hv p)).left = _
  rw [evaluate, Equiv.apply_symm_apply, output_left]
  exact Category.assoc _ _ _

lemma output_act (A : Obj G Z X) {Q : ArrowDescent.Obj G X} (d : Q ⟶ base A)
    (x : ArrowDescent.Sec Q) (k : X ⟶ G.X) :
    output A (actSec d (groupPt G (𝟙 X) k • x)) = k • output A (actSec d x) := by
  unfold actSec
  rw [(lower d).equivariant, output_smul]

lemma evaluate_proj (hv : R V.hom) (x : ArrowDescent.Sec (res (arrow X V) P)) :
    point X.hom Z V (evaluate e V hv (proj (arrow X V) P x)) =
      output (D.obj ⟨V, hv⟩) (actSec (e.hom ⟨V, hv⟩) x) := by
  rw [evaluate, Equiv.apply_symm_apply, Equiv.symm_apply_apply]

lemma evaluate_smul (hv : R V.hom) (l : V ⟶ ((baseChange X.hom).obj G).X)
    (p : V ⟶ (tor P).X) : evaluate e V hv (l • p) = l • evaluate e V hv p := by
  obtain ⟨k, hk⟩ := (groupPt G (arrow X V)).surjective l
  obtain ⟨x, hx⟩ := (proj (arrow X V) P).surjective p
  apply (point X.hom Z V).injective
  have hl : point X.hom G.X V l = k := by
    rw [← hk]
    exact Over.OverMorphism.ext (ArrowDescent.groupPt_left (arrow X V) k)
  rw [point_smul X.hom G Z, hl, ← hk, ← hx, ← ArrowDescent.proj_smul (arrow X V) P k x,
    evaluate_proj, evaluate_proj]
  exact output_act (D.obj ⟨V, hv⟩) (e.hom ⟨V, hv⟩) x k

end Local

section Overlaps

variable {P : ArrowDescent.Obj G X} {D : (quotient G Z).DescentData f}
    (e : torDatum f P ⟶ forgetDatum D)

/-- The transported maps to the original target agree across each comparison
in the canonical descent datum of the global torsor. -/
lemma overlap {i j : I} (a : Y ⟶ U i) (b : Y ⟶ U j) (w : a ≫ f i = b ≫ f j) :
    und ((torDatum f P).hom (b ≫ f j) a b w rfl) ≫ pr b (res (f j) P) ≫
        und (e.hom j) ≫ value (D.obj j) =
      pr a (res (f i) P) ≫ und (e.hom i) ≫ value (D.obj i) := by
  have h := congrArg und (e.comm (b ≫ f j) a b w rfl)
  let v : pull a (D.obj i) ⟶ pull b (D.obj j) := D.hom (b ≫ f j) a b w rfl
  change und (rmap a (e.hom i) ≫ underlying v) =
    und ((torDatum f P).hom (b ≫ f j) a b w rfl ≫ rmap b (e.hom j)) at h
  rw [und_comp, und_comp] at h
  have hv := value_comm v
  rw [value_pull, value_pull] at hv
  have hb := rmap_pr_assoc b (A := res (f j) P) (B := base (D.obj j)) (e.hom j) (value (D.obj j))
  have ha := rmap_pr_assoc a (A := res (f i) P) (B := base (D.obj i)) (e.hom i) (value (D.obj i))
  erw [← hb, ← Category.assoc, ← h, Category.assoc, hv]
  exact ha

end Overlaps

section Gluing

variable {P : ArrowDescent.Obj G X} {R : Sieve X.left} {V W' : Over X.left}
    {D : (quotient G Z).DescentData (arrows X R)}
    (e : torDatum (arrows X R) P ⟶ forgetDatum D)

set_option maxHeartbeats 1800000 in
/-- Evaluation at a refined test can be computed using a lift of the point
into the torsor over the coarser test. -/
lemma evaluate_refine (g : W' ⟶ V) (hv : R V.hom) (hw : R W'.hom)
    (p : W' ⟶ (tor P).X) (z : W'.left ⟶ (tor (res (arrow X V) P)).X.left)
    (hz : z ≫ pr (arrow X V) P = p.left)
    (hg : z ≫ (tor (res (arrow X V) P)).X.hom = g.left) :
    (evaluate e W' hw p).left ≫ pullback.fst Z.hom X.hom =
      z ≫ und (e.hom ⟨V, hv⟩) ≫ value (D.obj ⟨V, hv⟩) := by
  let k := (Over.map X.hom).map g
  let i : index (X := X) R := ⟨V, hv⟩
  let j : index (X := X) R := ⟨W', hw⟩
  let b := 𝟙 (test X W')
  have w : k ≫ arrows X R i = b ≫ arrows X R j := by
    rw [Category.id_comp]
    exact Over.OverMorphism.ext (Over.w g)
  let c : res k (res (arrow X V) P) ⟶ res b (res (arrow X W') P) :=
    (torDatum (arrows X R) P).hom (b ≫ arrows X R j) (i₁ := i) (i₂ := j) k b w rfl
  let y : ArrowDescent.Pt (res (arrow X V) P) k := Over.homMk z hg
  let x := (proj k (res (arrow X V) P)).symm y
  have hx : x.left ≫ pr k (res (arrow X V) P) = z := lift_left k _ y
  have hc : und c ≫ pr b (res (arrow X W') P) ≫ pr (arrow X W') P =
      pr k (res (arrow X V) P) ≫ pr (arrow X V) P :=
    Stack.canonical_proj (f := arrows X R) (tor P) (i := i) (j := j) k b w
  have he : (proj (arrow X W') P).symm p =
      proj b (res (arrow X W') P) (actSec c x) := by
    apply (proj (arrow X W') P).injective
    rw [Equiv.apply_symm_apply]
    apply Over.OverMorphism.ext
    rw [ArrowDescent.proj_left, ArrowDescent.proj_left]
    change p.left = ((x.left ≫ und c) ≫ pr b (res (arrow X W') P)) ≫ _
    rw [Category.assoc, Category.assoc, hc, ← Category.assoc, hx, hz]
  have ho : und c ≫ pr b (res (arrow X W') P) ≫ und (e.hom j) ≫ value (D.obj j) =
      pr k (res (arrow X V) P) ≫ und (e.hom i) ≫ value (D.obj i) :=
    overlap e (i := i) (j := j) k b w
  rw [evaluate_left, he, ArrowDescent.proj_left]
  change ((x.left ≫ und c) ≫ pr b (res (arrow X W') P)) ≫ und (e.hom j) ≫ value (D.obj j) = _
  rw [Category.assoc, Category.assoc, ho, ← Category.assoc, hx]

lemma evaluate_nat (g : W' ⟶ V) (hv : R V.hom) (hw : R W'.hom) (p : V ⟶ (tor P).X) :
    evaluate e W' hw (g ≫ p) = g ≫ evaluate e V hv p := by
  let x := (proj (arrow X V) P).symm p
  have hx : x.left ≫ pr (arrow X V) P = p.left := lift_left _ _ _
  have hy : x.left ≫ (tor (res (arrow X V) P)).X.hom = 𝟙 V.left := Over.w x
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · rw [evaluate_refine e g hv hw _ (g.left ≫ x.left) (by rw [Category.assoc, hx]; rfl)
      (by rw [Category.assoc, hy, Category.comp_id]), Over.comp_left, Category.assoc,
      Category.assoc g.left (evaluate e V hv p).left, evaluate_left]
  · exact (Over.w _).trans (Over.w _).symm

open ArrowDescent (coverOn mem_coverOn coverOn_mem)

variable (hR : R ∈ Scheme.fppfTopology X.left)
include hR

/-- Glue the evaluations of the universal point over the sieve pulled back
to the total space. -/
lemma glue :
    ∃ m : (tor P).X ⟶ (Over.pullback X.hom).obj Z,
      ∀ ⦃V : Over X.left⦄ (p : V ⟶ (tor P).X) (hv : R V.hom), p ≫ m = evaluate e V hv p := by
  have hs : Presieve.IsSheaf (Scheme.fppfTopology.over X.left)
      (yoneda.obj ((Over.pullback X.hom).obj Z)) :=
    GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _
  let x : Presieve.FamilyOfElements (yoneda.obj ((Over.pullback X.hom).obj Z))
      (coverOn (X := X) R (tor P).X).arrows :=
    fun {V} p hp => evaluate e V ((mem_coverOn (X := X) p).mp hp) p
  have hx : x.Compatible := by
    rw [Presieve.compatible_iff_sieveCompatible]
    intro V W p g hp
    exact evaluate_nat e g _ _ p
  obtain ⟨m, hm, _⟩ := hs _ (coverOn_mem hR (tor P).X) x hx
  exact ⟨m, fun _ p hv => hm p ((mem_coverOn (X := X) p).mpr hv)⟩

variable (m : (tor P).X ⟶ (Over.pullback X.hom).obj Z)
  (hm : ∀ ⦃V : Over X.left⦄ (p : V ⟶ (tor P).X) (hv : R V.hom), p ≫ m = evaluate e V hv p)
include hm

lemma glue_equivariant (k : V ⟶ ((baseChange X.hom).obj G).X) (p : V ⟶ (tor P).X) :
    (k • p) ≫ m = k • (p ≫ m) := by
  apply local_ext hR
  intro W g hw
  rw [← Category.assoc, ModObj.comp_smul, hm _ hw, evaluate_smul, ModObj.comp_smul,
    ← Category.assoc, hm _ hw]

omit hR in
/-- Evaluate on the total space of the restricted torsor to recover the
whole local map, including its dependence on the base coordinate. -/
lemma recover (i : index (X := X) R) :
    und (e.hom i) ≫ value (D.obj i) =
      pr (arrows X R i) P ≫ m.left ≫ pullback.fst Z.hom X.hom := by
  rcases i with ⟨V, hv⟩
  let A := (tor (res (arrow X V) P)).X
  let W : Over X.left := (Over.map V.hom).obj A
  let g : W ⟶ V := Over.homMk A.hom rfl
  let p : W ⟶ (tor P).X := Over.homMk (pr (arrow X V) P) pullback.condition
  have hw : R W.hom := R.downward_closed hv g.left
  have he := evaluate_refine e g hv hw p (𝟙 A.left) (Category.id_comp _) (Category.id_comp _)
  rw [← hm p hw, Over.comp_left, Category.assoc] at he
  exact (he.trans (Category.id_comp _)).symm

end Gluing

lemma effective [IsAffineHom G.X.hom] {R : Sieve X.left}
    (hR : R ∈ Scheme.fppfTopology X.left)
    (hf : Sieve.ofArrows _ (arrows X R) ∈ Scheme.fppfTopology.over S X) :
    ((quotient G Z).toDescentData (arrows X R)).EssSurj := by
  have := classifyingStackStatement G
  have := (classifying G).isEquivalence_toDescentData (arrows X R) hf
  constructor
  intro D
  let F := (classifying G).toDescentData (arrows X R)
  let P := F.objPreimage (forgetDatum D)
  let e : torDatum (arrows X R) P ⟶ forgetDatum D := (F.objObjPreimageIso (forgetDatum D)).hom
  obtain ⟨m, hm⟩ := glue e hR
  let A : Fiber G Z X := ⟨tor P, m, fun k p => glue_equivariant e hR m hm k p⟩
  exact ⟨A, ⟨isoOfCompatible A D e (recover e m hm)⟩⟩

lemma isEquivalence [IsAffineHom G.X.hom] (J : Sieve X)
    (hJ : J ∈ Scheme.fppfTopology.over S X) :
    ((quotient G Z).toDescentData (arrows X (Sieve.overEquiv X J))).IsEquivalence := by
  let R := Sieve.overEquiv X J
  have hR : R ∈ Scheme.fppfTopology X.left := hJ
  have hf : Sieve.ofArrows _ (arrows X R) ∈ Scheme.fppfTopology.over S X := by
    rw [ArrowDescent.sieve_eq]
    exact hJ
  have hfull : Nonempty ((quotient G Z).toDescentData (arrows X R)).FullyFaithful := by
    rw [Functor.FullyFaithful.nonempty_iff_map_bijective]
    exact map_bijective hR
  obtain ⟨ff⟩ := hfull
  have := ff.full
  have := ff.faithful
  have := effective (G := G) (Z := Z) hR hf
  exact {}

end Langlands.GroupScheme.FppfTorsor.QuotientObject.Descent

namespace Langlands.GroupScheme.FppfTorsor

/-- Fppf descent for scheme torsors under an affine group scheme with an
equivariant map to any scheme with a left action. -/
theorem quotientStackStatement : QuotientStackStatement.{u} := by
  intro S G hG Z hZ
  apply Pseudofunctor.IsStack.of_isStackFor
  intro X J hJ
  have he : Sieve.generate J.arrows = Sieve.generate
      (Presieve.ofArrows _ (ArrowDescent.arrows X (Sieve.overEquiv X J))) :=
    (Sieve.generate_sieve J).trans (ArrowDescent.sieve_eq J).symm
  rw [(QuotientObject.quotient G Z).isStackFor_iff_of_sieve_eq he,
    Pseudofunctor.isStackFor_ofArrows_iff]
  exact QuotientObject.Descent.isEquivalence J hJ

end Langlands.GroupScheme.FppfTorsor
