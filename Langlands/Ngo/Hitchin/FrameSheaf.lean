import Langlands.GroupScheme.TorsorTwistProof
import Langlands.GroupScheme.SchemeAction
import Langlands.GroupScheme.TorsorSheafModelProof
import Mathlib.CategoryTheory.Sites.Subsheaf

/-! # The torsor of field-preserving frames relative to an arbitrary pair -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open Langlands.AlgebraicGeometry.AlgebraicSpace
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.DiscProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

variable {S : Scheme.{u}} {G H : GroupScheme S} {Z : Over S} [ModObj G.X Z]
  (P Q : QuotientObject G Z)

/-- On the regular locus the auxiliary action on the reference torsor is
simply transitive on the fibres of its field. -/
structure RegularAction (H : GroupScheme S) where
  action : SchemeAction H P.P.X
  commute : ∀ {T : Over S} (h : T ⟶ H.X) (g : T ⟶ G.X) (p : T ⟶ P.P.X),
    action.act h (g • p) = g • action.act h p
  fixed : ∀ {T : Over S} (h : T ⟶ H.X) (p : T ⟶ P.P.X),
    action.act h p ≫ P.a.hom = p ≫ P.a.hom
  transitive : ∀ {T : Over S} (p q : T ⟶ P.P.X), p ≫ P.a.hom = q ≫ P.a.hom →
    ∃! h : T ⟶ H.X, action.act h p = q

/-- Field-preserving equivariant maps with a variable test parameter. -/
def frameSubfunctor : Subfunctor (Twist.sections P.P Q.P) where
  obj T := {x | ∀ {W : Over S} (t : W ⟶ T.unop) (p : W ⟶ P.P.X),
    (show Twist.Family P.P Q.P T.unop from x).val t p ≫ Q.a.hom = p ≫ P.a.hom}
  map f := by
    intro x hx W t p
    exact hx (t ≫ f.unop) p

abbrev Frame (T : Over S) := (frameSubfunctor P Q).toFunctor.obj (op T)

variable {P Q} {T W : Over S}

namespace Frame

abbrev family (x : Frame P Q T) : Twist.Family P.P Q.P T := x.val

lemma field (x : Frame P Q T) (t : W ⟶ T) (p : W ⟶ P.P.X) :
    x.family.val t p ≫ Q.a.hom = p ≫ P.a.hom := x.property t p

/-- A pair of points with the same field gives a frame over that test. -/
def ofPoints (p : T ⟶ P.P.X) (q : T ⟶ Q.P.X) (e : p ≫ P.a.hom = q ≫ Q.a.hom) :
    Frame P Q T := by
  refine ⟨Twist.pair p q, ?_⟩
  intro V t a
  let g := torsorDiff P.P.isIso_leftSMul (t ≫ p) a
  change (g • (t ≫ q)) ≫ Q.a.hom = a ≫ P.a.hom
  rw [Q.a.equivariant, Category.assoc, ← e, ← Category.assoc, ← P.a.equivariant,
    show g • (t ≫ p) = a from torsorDiff_smul _ _ _]

/-- Any equivariant map of torsors is bijective on the points of every test. -/
lemma bijective (x : Frame P Q T) (t : W ⟶ T) : Function.Bijective (x.family.val t) := by
  constructor
  · intro p r he
    obtain ⟨g, hg, _⟩ := P.P.simplyTransitive p r
    rw [← hg, x.family.equivariant] at he
    have eg : g = 1 := (Q.P.simplyTransitive _ _).unique he.symm (one_smul _ _)
    rw [← hg, eg, one_smul]
  · intro q
    let y := x.family.restrict t
    let a := fst W P.P.X
    let b := snd W P.P.X
    have : EffectiveEpi a.left := inferInstanceAs (EffectiveEpi (Limits.pullback.fst W.hom P.P.X.hom))
    obtain ⟨g, hg, _⟩ := Q.P.simplyTransitive (y.val a b) (a ≫ q)
    have ev {U : Over S} (i : U ⟶ W ⊗ P.P.X) :
        y.val (i ≫ a) (i ≫ (g • b)) = (i ≫ a) ≫ q := by
      rw [← y.naturality, y.equivariant, hg, Category.assoc]
    have comp {U : Over S} (i j : U ⟶ W ⊗ P.P.X) (e : i ≫ a = j ≫ a) : i ≫ (g • b) = j ≫ (g • b) := by
      have he := ev i
      rw [e, ← ev j] at he
      obtain ⟨k, hk, _⟩ := P.P.simplyTransitive (i ≫ (g • b)) (j ≫ (g • b))
      rw [← hk, y.equivariant] at he
      have ek : k = 1 := (Q.P.simplyTransitive _ _).unique he.symm (one_smul _ _)
      rw [← hk, ek, one_smul]
    obtain ⟨p, hp⟩ := CocycleTorsor.exists_desc a (g • b) comp
    refine ⟨p, ?_⟩
    apply CocycleTorsor.hom_ext_of_effectiveEpi a
    rw [x.family.naturality, hp]
    exact (y.equivariant a g b).trans hg

end Frame

variable (P Q)

theorem frame_isSheaf : Presheaf.IsSheaf (fppfTopology S) (frameSubfunctor P Q).toFunctor := by
  rw [isSheaf_iff_isSheaf_of_type]
  apply (Subfunctor.isSheaf_iff _ ((isSheaf_iff_isSheaf_of_type _ _).mp
    (Twist.isSheaf P.P Q.P))).mpr
  intro U x hx V t p
  let y : Twist.Family P.P Q.P U.unop := x
  change y.val t p ≫ Q.a.hom = p ≫ P.a.hom
  have hs : Presieve.IsSheaf (fppfTopology S) (yoneda.obj Z) :=
    GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _
  apply (hs.isSeparated (((frameSubfunctor P Q).sieveOfSection x).pullback t)
    ((fppfTopology S).pullback_stable t hx)).ext
  intro W i hi
  change i ≫ y.val t p ≫ Q.a.hom = i ≫ p ≫ P.a.hom
  have hv : y.val (𝟙 W ≫ i ≫ t) (i ≫ p) ≫ Q.a.hom = (i ≫ p) ≫ P.a.hom :=
    hi (𝟙 W) (i ≫ p)
  rw [Category.id_comp] at hv
  rw [← Category.assoc, y.naturality, hv, Category.assoc]

/-- A common field value after an fppf cover of the base. -/
def LocallyRelated : Prop :=
  ∃ U : Over S, Flat U.hom ∧ LocallyOfFinitePresentation U.hom ∧ Surjective U.hom ∧
    ∃ (p : U ⟶ P.P.X) (q : U ⟶ Q.P.X), p ≫ P.a.hom = q ≫ Q.a.hom

variable {P Q}

namespace RegularAction

variable (A : RegularAction P H)

/-- Precompose with inverse translation on the reference bundle. -/
def act (h : T ⟶ H.X) (x : Frame P Q T) : Frame P Q T := by
  let y : Twist.Family P.P Q.P T := {
    val := fun t p => x.family.val t (A.action.act (t ≫ h)⁻¹ p)
    naturality := by
      intro U V i t p
      rw [x.family.naturality, A.action.naturality, GrpObj.comp_inv, Category.assoc]
    equivariant := by
      intro U t g p
      rw [A.commute, x.family.equivariant] }
  refine ⟨y, ?_⟩
  intro W t p
  exact (x.field _ _).trans (A.fixed _ _)

lemma transitive_values (x : Frame P Q T) (t : W ⟶ T) (p : W ⟶ P.P.X) (q : W ⟶ Q.P.X)
    (e : q ≫ Q.a.hom = p ≫ P.a.hom) : ∃! h : W ⟶ H.X, x.family.val t (A.action.act h p) = q := by
  obtain ⟨r, rfl⟩ := (x.bijective t).surjective q
  obtain ⟨h, he, hu⟩ := A.transitive p r (e.symm.trans (x.field _ _))
  exact ⟨h, congrArg _ he, fun g hg => hu g ((x.bijective t).injective hg)⟩

/-- The unique translation relating two local frames descends because it is
independent of the point of the reference torsor. -/
theorem transitive_frames (x y : Frame P Q T) : ∃! h : T ⟶ H.X, A.act h x = y := by
  let a := fst T P.P.X
  let b := snd T P.P.X
  have : EffectiveEpi a.left := inferInstanceAs (EffectiveEpi (Limits.pullback.fst T.hom P.P.X.hom))
  obtain ⟨d, hd, hu⟩ := A.transitive_values x a b (y.family.val a b) (y.field _ _)
  have eval {U : Over S} (i : U ⟶ T ⊗ P.P.X) :
      x.family.val (i ≫ a) (A.action.act (i ≫ d) (i ≫ b)) = y.family.val (i ≫ a) (i ≫ b) := by
    rw [← A.action.naturality, ← x.family.naturality, hd, y.family.naturality]
  have comp {U : Over S} (i j : U ⟶ T ⊗ P.P.X) (e : i ≫ a = j ≫ a) : i ≫ d = j ≫ d := by
    obtain ⟨g, hg, _⟩ := P.P.simplyTransitive (i ≫ b) (j ≫ b)
    apply (A.transitive_values x (j ≫ a) (j ≫ b) (y.family.val _ _) (y.field _ _)).unique _ (eval j)
    rw [← e, ← hg, A.commute, x.family.equivariant, y.family.equivariant, eval]
  obtain ⟨h, hh⟩ := CocycleTorsor.exists_desc a d comp
  refine ⟨h⁻¹, ?_, ?_⟩
  · apply Subtype.ext
    apply Twist.Family.ext
    funext U t p
    change x.family.val t (A.action.act (t ≫ h⁻¹)⁻¹ p) = y.family.val t p
    rw [GrpObj.comp_inv, inv_inv]
    have e := eval (lift t p)
    rw [← hh, ← Category.assoc] at e
    simpa only [a, b, lift_fst, lift_snd] using e
  · intro l hl
    apply inv_eq_iff_eq_inv.mp
    apply CocycleTorsor.hom_ext_of_effectiveEpi a
    rw [hh, GrpObj.comp_inv]
    apply hu
    exact congrArg (fun z : Frame P Q T => z.family.val a b) hl

variable (Q)

/-- The simply transitive action on the presheaf of relative frames. -/
def frameAction : PresheafTorsor.Action H (frameSubfunctor P Q).toFunctor where
  act h x := A.act h x
  one_act := by
    intro T x
    apply Subtype.ext
    apply Twist.Family.ext
    funext W t p
    change (Frame.family x).val t (A.action.act (t ≫ (1 : T ⟶ H.X))⁻¹ p) = _
    rw [MonObj.comp_one, inv_one, A.action.act_one]
  mul_act := by
    intro T h g x
    apply Subtype.ext
    apply Twist.Family.ext
    funext W t p
    change (Frame.family x).val t (A.action.act (t ≫ (h * g))⁻¹ p) = _
    rw [MonObj.comp_mul, mul_inv_rev, A.action.act_mul]
    rfl
  naturality := by
    intro T V i h x
    apply Subtype.ext
    apply Twist.Family.ext
    funext W t p
    change (Frame.family x).val (t ≫ i) (A.action.act ((t ≫ i) ≫ h)⁻¹ p) = _
    rw [Category.assoc t i h]
    rfl
  simplyTransitive x y := A.transitive_frames x y

/-- The sheaf torsor of isomorphisms out of the reference pair. -/
def frameTorsor (e : LocallyRelated P Q) : PresheafTorsor.Fppf H where
  F := (frameSubfunctor P Q).toFunctor
  action := A.frameAction Q
  isSheaf := frame_isSheaf P Q
  locallyNonempty := by
    intro T
    obtain ⟨U, hf, hl, hs, p, q, eq⟩ := e
    let a := fst T U
    have : Flat a.left := inferInstanceAs (Flat (Limits.pullback.fst T.hom U.hom))
    have : LocallyOfFinitePresentation a.left :=
      inferInstanceAs (LocallyOfFinitePresentation (Limits.pullback.fst T.hom U.hom))
    have : Surjective a.left := inferInstanceAs (Surjective (Limits.pullback.fst T.hom U.hom))
    apply (fppfTopology S).superset_covering ?_ (generate_singleton_mem_fppfTopology a)
    rw [Sieve.generate_le_iff, Presieve.singleton_le_iff]
    exact ⟨(frameSubfunctor P Q).toFunctor.map (snd T U).op (Frame.ofPoints p q eq)⟩

end RegularAction
end Langlands.Ngo.Hitchin.DiscProduct
