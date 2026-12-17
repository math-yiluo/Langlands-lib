import Langlands.GroupScheme.TorsorClassifyingStack.Points
import Langlands.GroupScheme.TorsorClassifyingStack.Models

/-! # Compatible local points for fppf descent data -/

noncomputable section
universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open scoped CategoryTheory.MonObj CategoryTheory.Obj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000

namespace Langlands.GroupScheme.FppfTorsor.Stack

variable {S : Scheme.{u}} {G : GroupScheme S} {X : Over S}
    {I : Type (u+1)} {U : I → Over S} {f : ∀ i, U i ⟶ X}
    {V W Y Z : Over X.left}

/-- A factorization through one of the arrows of the descent family. -/
structure Route (f : ∀ i, U i ⟶ X) (V : Over X.left) where
  i : I
  a : (Over.map X.hom).obj V ⟶ U i
  w : a.left ≫ (f i).left = V.hom

namespace Route

def pre (r : Route f V) (t : W ⟶ V) : Route f W where
  i := r.i
  a := (Over.map X.hom).map t ≫ r.a
  w := by
    change (t.left ≫ r.a.left) ≫ (f r.i).left = W.hom
    rw [Category.assoc, r.w, Over.w]

lemma same (r s : Route f V) : r.a ≫ f r.i = s.a ≫ f s.i :=
  Over.OverMorphism.ext (r.w.trans s.w.symm)

abbrev Point (D : Datum G f) (r : Route f V) := Pt (obj D r.i) r.a

def transfer (D : Datum G f) (r s : Route f V) (x : Point D r) : Point D s :=
  send (P := obj D r.i) (Q := obj D s.i) r.a s.a (hom D r.a s.a (same r s)) x

lemma transfer_self (D : Datum G f) (r : Route f V) (x : Point D r) :
    transfer D r r x = x := by
  unfold transfer
  rw [hom_self D r.a, send_id (P := obj D r.i)]

lemma transfer_trans (D : Datum G f) (r s t : Route f V) (x : Point D r) :
    transfer D s t (transfer D r s x) = transfer D r t x := by
  unfold transfer
  rw [send_comp (P := obj D r.i) (Q := obj D s.i) (R := obj D t.i) r.a s.a t.a,
    hom_comp D r.a s.a t.a (same r s) (same s t)]

abbrev restrict (D : Datum G f) (r : Route f V) (t : W ⟶ V) (x : Point D r) :
    Point D (r.pre t) := Stack.pre (P := obj D r.i) r.a ((Over.map X.hom).map t) x

lemma transfer_pre (D : Datum G f) (r s : Route f V) (t : W ⟶ V) (x : Point D r) :
    transfer D (r.pre t) (s.pre t) (restrict D r t x) = restrict D s t (transfer D r s x) :=
  send_pre D r.a s.a (same r s) x ((Over.map X.hom).map t)

lemma transfer_eq (D : Datum G f) {i : I} {a b : (Over.map X.hom).obj V ⟶ U i}
    {w : a.left ≫ (f i).left = V.hom} {v : b.left ≫ (f i).left = V.hom} (e : a = b)
    (x : Point D (V := V) ⟨i, a, w⟩) :
    (transfer D (V := V) ⟨i, a, w⟩ ⟨i, b, v⟩ x).left = x.left := by
  subst b
  rw [transfer_self]

end Route

open Route

/-- Values on all test arrows equipped with a factorization, compatible with changes of
factorization and with further restriction. -/
structure Family (D : Datum G f) (V : Over X.left) where
  val : ∀ {W : Over X.left}, (W ⟶ V) → (r : Route f W) → Point D r
  compat : ∀ {W : Over X.left} (t : W ⟶ V) (r s : Route f W),
    transfer D r s (val t r) = val t s
  natural : ∀ {W Y : Over X.left} (t : W ⟶ V) (r : Route f W) (l : Y ⟶ W),
    val (l ≫ t) (r.pre l) = restrict D r l (val t r)

namespace Family
variable {D : Datum G f}

@[ext] lemma ext {x y : Family D V}
    (h : ∀ {W : Over X.left} (t : W ⟶ V) (r : Route f W), x.val t r = y.val t r) : x = y := by
  cases x
  cases y
  congr
  funext W t r
  exact h t r

def map (t : W ⟶ V) (x : Family D V) : Family D W where
  val l r := x.val (l ≫ t) r
  compat l := x.compat (l ≫ t)
  natural k r l := by rw [Category.assoc, x.natural]

def presheaf (D : Datum G f) : (Over X.left)ᵒᵖ ⥤ Type (u+1) where
  obj V := Family D V.unop
  map t := ↾(map t.unop)
  map_id V := by
    apply ConcreteCategory.hom_ext
    intro x
    apply ext
    intro W t r
    change x.val (t ≫ 𝟙 _) r = _
    rw [Category.comp_id]
    rfl
  map_comp g h := by
    apply ConcreteCategory.hom_ext
    intro x
    apply ext
    intro W t r
    change x.val (t ≫ h.unop ≫ g.unop) r = x.val ((t ≫ h.unop) ≫ g.unop) r
    rw [Category.assoc]

def extend (D : Datum G f) (r : Route f V) (x : Point D r) : Family D V where
  val t s := transfer D (r.pre t) s (restrict D r t x)
  compat t s q := transfer_trans D _ s q _
  natural t s l := by
    rw [← transfer_pre, ← transfer_trans D (r.pre (l ≫ t)) ((r.pre t).pre l) (s.pre l)]
    congr 1
    apply Over.OverMorphism.ext
    refine (transfer_eq D (i := r.i) (a := (r.pre (l ≫ t)).a) (b := ((r.pre t).pre l).a)
      (by simp [Route.pre]) _).trans ?_
    exact Category.assoc l.left t.left x.left

def eval (D : Datum G f) (r : Route f V) : Family D V ≃ Point D r where
  toFun x := x.val (𝟙 _) r
  invFun := extend D r
  left_inv x := by
    apply ext
    intro W t s
    change transfer D (r.pre t) s (restrict D r t (x.val (𝟙 _) r)) = _
    rw [← x.natural, Category.comp_id, x.compat]
  right_inv x := by
    apply Over.OverMorphism.ext
    change (transfer D (r.pre (𝟙 V)) r (restrict D r (𝟙 V) x)).left = x.left
    refine (transfer_eq D (i := r.i) (a := (r.pre (𝟙 V)).a) (b := r.a)
      (by simp [Route.pre]) _).trans ?_
    exact Category.id_comp _

lemma eval_map (D : Datum G f) (t : W ⟶ V) (x : Family D V) (r : Route f W) :
    eval D r (map t x) = x.val t r := by
  change x.val (𝟙 _ ≫ t) r = _
  rw [Category.id_comp]

end Family

abbrev sieve (f : ∀ i, U i ⟶ X) : Sieve X.left :=
  Sieve.ofArrows (fun i => (U i).left) (fun i => (f i).left)

def Route.choose (h : sieve f V.hom) : Route f V where
  i := Sieve.ofArrows.i h
  a := Over.homMk (Sieve.ofArrows.h h) (by
    change _ ≫ (U _).hom = V.hom ≫ X.hom
    rw [← Over.w (f (Sieve.ofArrows.i h)), ← Category.assoc]
    exact congrArg (fun g => g ≫ X.hom) (Sieve.ofArrows.fac h))
  w := Sieve.ofArrows.fac h

namespace Family

/-- Evaluate the restriction to a test scheme with a chosen factorization. -/
abbrev toBase (V : Over X.left) (Z : Over V.left) : (Over.map V.hom).obj Z ⟶ V :=
  Over.homMk Z.hom rfl

lemma toBase_naturality (V : Over X.left) {Y Z : Over V.left} (t : Y ⟶ Z) :
    (Over.map V.hom).map t ≫ toBase V Z = toBase V Y :=
  Over.OverMorphism.ext (Over.w t)

def localRep (D : Datum G f) (r : Route f V) :
    ((Over.map V.hom).op ⋙ presheaf D).RepresentableBy ((obj D r.i).pullback r.a.left).X where
  homEquiv {Z} := ((obj D r.i).pullbackPointsEquiv r.a.left Z).trans
    (eval D (r.pre (toBase V Z))).symm
  homEquiv_comp {Y Z} t x := by
    apply (eval D (r.pre (toBase V Y))).injective
    let y := (eval D (r.pre (toBase V Z))).symm ((obj D r.i).pullbackPointsEquiv r.a.left Z x)
    change eval D _ ((eval D (r.pre (toBase V Y))).symm _) =
      eval D (r.pre (toBase V Y)) (map ((Over.map V.hom).map t) y)
    rw [Equiv.apply_symm_apply, eval_map, pullbackPointsEquiv_naturality]
    have h := y.natural (𝟙 _) (r.pre (toBase V Z)) ((Over.map V.hom).map t)
    rw [Category.comp_id] at h
    rw [← y.compat _ ((r.pre (toBase V Z)).pre ((Over.map V.hom).map t)), h]
    apply Over.OverMorphism.ext
    have he : (eval D (r.pre (toBase V Z))) y = (obj D r.i).pullbackPointsEquiv r.a.left Z x :=
      Equiv.apply_symm_apply _ _
    refine Eq.trans ?_ (transfer_eq D (i := r.i)
      (a := ((r.pre (toBase V Z)).pre ((Over.map V.hom).map t)).a)
      (b := (r.pre (toBase V Y)).a) (by
        change (Over.map X.hom).map _ ≫ (Over.map X.hom).map _ ≫ _ = _
        rw [← Category.assoc, ← Functor.map_comp, toBase_naturality]
        rfl) _).symm
    exact congrArg (fun z => t.left ≫ z.left) he.symm

lemma localSheaf (D : Datum G f) (r : Route f V) (T : Sieve V)
    (hT : T ∈ Scheme.fppfTopology.over X.left V) : Presieve.IsSheafFor (presheaf D) T.arrows := by
  let Z := Over.mk (𝟙 V.left)
  let e : (Over.map V.hom).obj Z ≅ V := Over.isoMk (Iso.refl V.left) (by simp [Z])
  let R : Sieve Z := (Sieve.overEquiv Z).symm (Sieve.overEquiv V T)
  have hR : R ∈ Scheme.fppfTopology.over V.left Z := by
    unfold R
    rw [GrothendieckTopology.mem_over_iff, OrderIso.apply_symm_apply]
    exact hT
  have := (localRep D r).isRepresentable
  have hs : Presieve.IsSheaf (Scheme.fppfTopology.over V.left) ((Over.map V.hom).op ⋙ presheaf D) :=
    GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _
  have hh := (Presieve.isSheafFor_over_map_op_comp_iff V.hom (presheaf D) R e).mp (hs R hR)
  have eq : Sieve.pullback e.inv (Sieve.functorPushforward (Over.map V.hom) R) = T := by
    apply (Sieve.overEquiv V).injective
    unfold R
    rw [Sieve.overEquiv_pullback, Sieve.functorPushforward_over_map, OrderIso.apply_symm_apply]
    exact Sieve.pullback_id
  rwa [eq] at hh

variable {D : Datum G f} {T : Sieve V} (hT : T ∈ Scheme.fppfTopology.over X.left V)
    {x : Presieve.FamilyOfElements (presheaf D) T.arrows} (hx : x.Compatible)

def glue (t : W ⟶ V) (r : Route f W) : Family D W :=
  (localSheaf D r (T.pullback t) ((Scheme.fppfTopology.over X.left).pullback_stable t hT)).amalgamate
    (x.pullback t) (hx.pullback t)

lemma glue_unique (t : W ⟶ V) (r : Route f W) (y : Family D W)
    (hy : (x.pullback t).IsAmalgamation y) : y = glue hT hx t r :=
  (localSheaf D r (T.pullback t) ((Scheme.fppfTopology.over X.left).pullback_stable t hT)
    _ (hx.pullback t)).unique hy (Presieve.IsSheafFor.isAmalgamation _ (hx.pullback t))

lemma glue_eq (t : W ⟶ V) (r s : Route f W) : glue hT hx t r = glue hT hx t s :=
  glue_unique hT hx t s _ (Presieve.IsSheafFor.isAmalgamation _ (hx.pullback t))

lemma glue_map (t : W ⟶ V) (r : Route f W) (l : Y ⟶ W) (s : Route f Y) :
    map l (glue hT hx t r) = glue hT hx (l ≫ t) s := by
  apply glue_unique
  intro Z a ha
  change (presheaf D).map a.op ((presheaf D).map l.op (glue hT hx t r)) = x (a ≫ l ≫ t) ha
  rw [← Functor.map_comp_apply, ← op_comp]
  change T (a ≫ l ≫ t) at ha
  have ha' : T ((a ≫ l) ≫ t) := by rwa [Category.assoc]
  exact (Presieve.IsSheafFor.valid_glue _ (hx.pullback t) (a ≫ l) ha').trans
    (congrArg (fun g : {m : Z ⟶ V // T m} => x g.val g.property)
      (show (⟨_, ha'⟩ : {m : Z ⟶ V // T m}) = ⟨_, ha⟩ from Subtype.ext (Category.assoc _ _ _)))

lemma glue_mem (t : W ⟶ V) (r : Route f W) (ht : T t) : x t ht = glue hT hx t r := by
  apply glue_unique
  intro Y l hl
  exact (hx.to_sieveCompatible t l ht).symm

def amalgamation : Family D V where
  val t r := eval D r (glue hT hx t r)
  compat t r s := by
    rw [glue_eq hT hx t r s]
    exact (glue hT hx t s).compat _ _ _
  natural t r l := by
    rw [← glue_map hT hx t r l, eval_map]
    have h := (glue hT hx t r).natural (𝟙 _) r l
    rw [Category.comp_id] at h
    exact h

lemma isSheaf (D : Datum G f) : Presheaf.IsSheaf (Scheme.fppfTopology.over X.left) (presheaf D) := by
  rw [isSheaf_iff_isSheaf_of_type]
  intro V T hT x hx
  refine ⟨amalgamation hT hx, ?_, ?_⟩
  · intro W t ht
    apply ext
    intro Y l r
    change eval D r (glue hT hx (l ≫ t) r) = (show Family D W from x t ht).val l r
    rw [← glue_mem hT hx _ _ (T.downward_closed ht l), hx.to_sieveCompatible t l ht]
    exact eval_map D l _ r
  · intro y hy
    apply ext
    intro W t r
    change (show Family D V from y).val t r = eval D r (glue hT hx t r)
    rw [← eval_map D t _ r]
    apply congrArg
    apply glue_unique
    intro Y l hl
    change (presheaf D).map l.op ((presheaf D).map t.op y) = _
    rw [← Functor.map_comp_apply, ← op_comp]
    exact hy (l ≫ t) hl

/-- The pullback model is affine and fppf, including over non-affine test schemes. -/
def model [IsAffineHom G.X.hom] (D : Datum G f) (r : Route f V) :
    DescentModel.Model ((Over.map V.hom).op ⋙ presheaf D) where
  X := ((obj D r.i).pullback r.a.left).X
  iso := Functor.RepresentableBy.equivUliftYonedaIso.{u+1} _ _ (localRep D r)
  affine := by
    have hG : IsAffineHom ((baseChange (U r.i).hom).obj G).X.hom :=
      MorphismProperty.pullback_snd (P := @IsAffineHom) G.X.hom (U r.i).hom inferInstance
    exact MorphismProperty.pullback_snd (P := @IsAffineHom) _ r.a.left (obj D r.i).affine
  flat := ((obj D r.i).pullback r.a.left).flat
  lfp := ((obj D r.i).pullback r.a.left).lfp
  surj := ((obj D r.i).pullback r.a.left).surjective

theorem exists_representation [IsAffineHom G.X.hom] (D : Datum G f) (h : sieve f ∈ Scheme.fppfTopology X.left) :
    ∃ P : Over X.left, Nonempty ((presheaf D).RepresentableBy P) ∧ Flat P.hom ∧
      LocallyOfFinitePresentation P.hom ∧ Surjective P.hom :=
  DescentModel.exists_representation (isSheaf D) h
    (fun q hq => model D (Route.choose (V := Over.mk q) hq))

end Family
end Langlands.GroupScheme.FppfTorsor.Stack
