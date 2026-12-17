import Langlands.Ngo.Counting.TorsorRealization
import Langlands.AlgebraicGeometry.AlgebraicSpace.FppfQuotientRepresentability

/-! # Torsors of natural cocycles in fppf sheaves -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme Langlands.GroupScheme.PresheafTorsor
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.AlgebraicGeometry.AlgebraicSpace

namespace Langlands.Ngo.Counting.Realization

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {S : Scheme.{u}} {U T V W : Over S} {G : GroupScheme S}
  {F : (Over S)ᵒᵖ ⥤ Type (u+1)}

section Cover

variable (U) [Flat U.hom] [LocallyOfFinitePresentation U.hom] [Surjective U.hom]

theorem cover_fst (T : Over S) :
    Sieve.generate (Presieve.singleton (fst T U)) ∈ fppfTopology S T := by
  have h : IsPullback (fst T U).left (snd T U).left T.hom U.hom :=
    IsPullback.of_hasPullback T.hom U.hom
  have : Flat (fst T U).left :=
    MorphismProperty.of_isPullback (P := @Flat) h.flip inferInstance
  have : LocallyOfFinitePresentation (fst T U).left :=
    MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) h.flip inferInstance
  have : Surjective (fst T U).left :=
    MorphismProperty.of_isPullback (P := @Surjective) h.flip inferInstance
  exact generate_singleton_mem_fppfTopology _

theorem sheaf_fst (hF : CategoryTheory.Presheaf.IsSheaf (fppfTopology S) F) (T : Over S) :
    Presieve.IsSheafFor F (Presieve.singleton (fst T U)) :=
  (Presieve.isSheafFor_iff_generate _).mpr
    ((isSheaf_iff_isSheaf_of_type _ _).mp hF _ (cover_fst U T))

theorem ext_local (hF : CategoryTheory.Presheaf.IsSheaf (fppfTopology S) F)
    {x y : F.obj (op T)} (h : ∀ {V : Over S} (t : V ⟶ T) (_ : V ⟶ U),
      F.map t.op x = F.map t.op y) : x = y :=
  Presieve.isSeparatedFor_singleton.mp (sheaf_fst U hF T).isSeparatedFor (h (fst T U) (snd T U))

theorem hom_ext_local {f g : T ⟶ W}
    (h : ∀ {V : Over S} (t : V ⟶ T) (_ : V ⟶ U), t ≫ f = t ≫ g) : f = g :=
  congrArg ULift.down (ext_local U ((schemeSheaf S).obj W).property
    (x := ULift.up f) (y := ULift.up g) (fun t a => congrArg ULift.up (h t a)))

/-- A section defined naturally on tests with a chosen lift to the cover
and independent of that lift descends. -/
theorem descend (hF : CategoryTheory.Presheaf.IsSheaf (fppfTopology S) F)
    (b : ∀ {V : Over S}, (V ⟶ T) → (V ⟶ U) → F.obj (op V))
    (hn : ∀ {V W : Over S} (s : W ⟶ V) (t : V ⟶ T) (a : V ⟶ U),
      F.map s.op (b t a) = b (s ≫ t) (s ≫ a))
    (hi : ∀ {V : Over S} (t : V ⟶ T) (a a' : V ⟶ U), b t a = b t a') :
    ∃ x : F.obj (op T), ∀ {V : Over S} (t : V ⟶ T) (a : V ⟶ U),
      F.map t.op x = b t a := by
  obtain ⟨x, hx, -⟩ := Presieve.isSheafFor_singleton.mp (sheaf_fst U hF T)
    (b (fst T U) (snd T U)) (by intro W p q h; rw [hn, hn, h, hi _ (p ≫ _) (q ≫ _)])
  refine ⟨x, ?_⟩
  intro V t a
  have he := congrArg (F.map (lift t a).op) hx
  rw [hn, lift_fst, lift_snd, ← Functor.map_comp_apply, ← op_comp, lift_fst] at he
  exact he

theorem descendHom (b : ∀ {V : Over S}, (V ⟶ T) → (V ⟶ U) → (V ⟶ W))
    (hn : ∀ {V V' : Over S} (s : V' ⟶ V) (t : V ⟶ T) (a : V ⟶ U),
      s ≫ b t a = b (s ≫ t) (s ≫ a))
    (hi : ∀ {V : Over S} (t : V ⟶ T) (a a' : V ⟶ U), b t a = b t a') :
    ∃ x : T ⟶ W, ∀ {V : Over S} (t : V ⟶ T) (a : V ⟶ U), t ≫ x = b t a := by
  obtain ⟨x, hx⟩ := descend U (T := T) ((schemeSheaf S).obj W).property
    (fun t a => ULift.up (b t a)) (fun s t a => congrArg ULift.up (hn s t a))
    (fun t a a' => congrArg ULift.up (hi t a a'))
  exact ⟨x.down, fun t a => congrArg ULift.down (hx t a)⟩

end Cover

variable (ξ : Cocycle G U)

/-- The coordinate of a section relative to each local trivialization. -/
@[ext] structure Family (T : Over S) where
  val : ∀ {V : Over S}, (V ⟶ T) → (V ⟶ U) → (V ⟶ G.X)
  res : ∀ {V W : Over S} (s : W ⟶ V) (t : V ⟶ T) (a : V ⟶ U),
    s ≫ val t a = val (s ≫ t) (s ≫ a)
  changeLift : ∀ {V : Over S} (t : V ⟶ T) (a b : V ⟶ U),
    val t b = val t a * ξ.toFun a b

def families : (Over S)ᵒᵖ ⥤ Type (u+1) where
  obj T := Family ξ T.unop
  map f := ↾fun x => {
    val := fun t a => x.val (t ≫ f.unop) a
    res := by intros; rw [x.res, Category.assoc]
    changeLift := fun _ a b => x.changeLift _ a b }
  map_id := by intro T; ext x; simp
  map_comp := by intro T T' T'' f g; ext x; simp

/-- Glue each coordinate along the covering sieve pulled back to its test. -/
theorem families_sheaf : CategoryTheory.Presheaf.IsSheaf (fppfTopology S) (families ξ) := by
  rw [isSheaf_iff_isSheaf_of_type]
  intro T R hR xs hxs
  have hs {V : Over S} (t : V ⟶ T) := (isSheaf_iff_isSheaf_of_type _ _).mp
    ((schemeSheaf S).obj G.X).property _ ((fppfTopology S).pullback_stable t hR)
  have hx {V W : Over S} (t : V ⟶ T) (s : W ⟶ V) (h : R t)
      (u : W ⟶ T) (hu : R u) (e : u = s ≫ t) (a : W ⟶ U) :
      (show Family ξ W from xs u hu).val (𝟙 _) a = (show Family ξ V from xs t h).val s a := by
    subst u
    rw [hxs.to_sieveCompatible]
    change (show Family ξ V from xs t h).val (𝟙 _ ≫ s) a = _
    rw [Category.id_comp]
  have glue {V : Over S} (t : V ⟶ T) (a : V ⟶ U) : ∃ f : V ⟶ G.X,
      ∀ {W : Over S} (s : W ⟶ V) (h : R (s ≫ t)),
        s ≫ f = (show Family ξ W from xs (s ≫ t) h).val (𝟙 _) (s ≫ a) := by
    let v : Presieve.FamilyOfElements ((schemeYoneda S).obj G.X) (R.pullback t).arrows :=
      fun W s h => ULift.up ((show Family ξ W from xs (s ≫ t) h).val (𝟙 _) (s ≫ a))
    have hv : v.Compatible := by
      rw [Presieve.compatible_iff_sieveCompatible]
      intro W W' s r h
      apply ULift.ext
      change (show Family ξ W' from xs ((r ≫ s) ≫ t) _).val _ _ =
        r ≫ (show Family ξ W from xs (s ≫ t) h).val _ _
      rw [hx (s ≫ t) r h _ _ (Category.assoc _ _ _), Family.res, Category.comp_id, Category.assoc]
    obtain ⟨y, hy, -⟩ := hs t v hv
    exact ⟨y.down, fun s h => congrArg ULift.down (hy s h)⟩
  choose f hf using @glue
  have he {V : Over S} (t : V ⟶ T) {g g' : V ⟶ G.X}
      (h : ∀ {W : Over S} (s : W ⟶ V), R (s ≫ t) → s ≫ g = s ≫ g') : g = g' := by
    apply_fun ULift.up.{u+1} using ULift.up_injective
    exact (hs t).isSeparatedFor.ext (fun {_ s} h' => congrArg ULift.up (h s h'))
  let y : Family ξ T := {
    val := @f
    res := by
      intro V W r t a
      apply he (r ≫ t)
      intro Z s h
      rw [← Category.assoc, hf t a (s ≫ r) (by rwa [Category.assoc]), hf _ _ _ h]
      rw [hx _ (𝟙 Z) h _ _ (by simp), Category.assoc]
    changeLift := by
      intro V t a b
      apply he t
      intro W s h
      rw [MonObj.comp_mul, hf _ _ _ h, hf _ _ _ h, ← ξ.naturality, Family.changeLift _ _ (s ≫ a)] }
  have hy : xs.IsAmalgamation y := by
    intro V t h
    apply Family.ext
    funext W s a
    change f (s ≫ t) a = (show Family ξ V from xs t h).val s a
    have hh := hf (s ≫ t) a (𝟙 W) (R.downward_closed (R.downward_closed h s) _)
    rw [hx _ s h _ _ (by simp), Category.id_comp, Category.id_comp] at hh
    exact hh
  refine ⟨y, hy, ?_⟩
  intro z hz
  apply Family.ext
  funext V t a
  apply he t
  intro W s h
  rw [Family.res, Family.res]
  have hh := (hz (s ≫ t) h).trans (hy (s ≫ t) h).symm
  have eq := congrArg (fun p : Family ξ W => p.val (𝟙 W) (s ≫ a)) hh
  change (show Family ξ T from z).val (𝟙 W ≫ s ≫ t) _ = y.val (𝟙 W ≫ s ≫ t) _ at eq
  rw [Category.id_comp] at eq
  exact eq

/-- Left translation in every coordinate. -/
def translate (g : T ⟶ G.X) (x : Family ξ T) : Family ξ T where
  val t a := (t ≫ g) * x.val t a
  res s t a := by rw [MonObj.comp_mul, x.res, Category.assoc]
  changeLift t a b := by rw [x.changeLift t a b, mul_assoc]

variable [Flat U.hom] [LocallyOfFinitePresentation U.hom] [Surjective U.hom]

def familyAction : PresheafTorsor.Action G (families ξ) where
  act := fun g x => translate ξ g x
  one_act := by
    intro T x
    apply Family.ext
    funext V t a
    simp [translate]
  mul_act := by
    intro T g h x
    apply Family.ext
    funext V t a
    simp only [translate, MonObj.comp_mul, mul_assoc]
  naturality := by
    intro T V s g x
    apply Family.ext
    funext W t a
    simp [families, translate]
  simplyTransitive := by
    intro T x y
    change Family ξ T at x y
    obtain ⟨g, hg⟩ := descendHom U (T := T) (W := G.X)
      (fun t a => y.val t a * (x.val t a)⁻¹)
      (by intros; rw [MonObj.comp_mul, GrpObj.comp_inv, y.res, x.res])
      (by intro V t a b; rw [y.changeLift t a b, x.changeLift t a b]; group)
    refine ⟨g, ?_, ?_⟩
    · apply Family.ext
      funext V t a
      change (t ≫ g) * x.val t a = y.val t a
      rw [hg t a, inv_mul_cancel_right]
    · intro g' hg'
      apply hom_ext_local U
      intro V t a
      rw [hg t a]
      exact (eq_mul_inv_iff_mul_eq).mpr (congrArg (fun p : Family ξ T => p.val t a) hg')

/-- The tautological section on the cover. -/
def taut : Family ξ U where
  val := ξ.toFun
  res s t a := (ξ.naturality s t a).symm
  changeLift := ξ.cocycle

def torsor : Fppf G where
  F := families ξ
  isSheaf := families_sheaf ξ
  action := familyAction ξ
  locallyNonempty T := by
    apply (fppfTopology S).superset_covering _ (cover_fst U T)
    rw [Sieve.generate_le_iff]
    rintro V t ⟨⟩
    exact ⟨(families ξ).map (snd T U).op (taut ξ)⟩

/-- Realize an all-test cocycle together with its compatible local map. -/
theorem realize {X : Over S} [SchemeAction G X] (m : U ⟶ X)
    (hm : ∀ {V : Over S} (a b : V ⟶ U), ξ.toFun a b • (b ≫ m) = a ≫ m) :
    ∃ (A : QuotientObject G X) (x : A.P.F.obj (op U)),
      (A.a.app _ x).down = m ∧ ∀ {V : Over S} (a b : V ⟶ U),
        A.P.action.act (ξ.toFun a b) (A.P.F.map b.op x) = A.P.F.map a.op x := by
  have hpoint (T : Over S) (x : Family ξ T) : ∃ f : T ⟶ X,
      ∀ {V : Over S} (t : V ⟶ T) (a : V ⟶ U), t ≫ f = x.val t a • (a ≫ m) := by
    apply descendHom U
    · intro V W s t a
      rw [ModObj.comp_smul, x.res, Category.assoc]
    · intro V t a b
      rw [x.changeLift t a b, mul_smul, hm]
  choose p hp using hpoint
  let f : (torsor ξ).F ⟶ (schemeYoneda S).obj X := {
    app := fun T => ↾fun x => ULift.up (p T.unop x)
    naturality := by
      intro T V r
      apply ConcreteCategory.hom_ext
      intro x
      apply ULift.ext
      change p V.unop ((families ξ).map r x) = r.unop ≫ p T.unop x
      apply hom_ext_local U
      intro W t a
      rw [hp _ _ t a, ← Category.assoc, hp _ _ _ a]
      rfl }
  let A : QuotientObject G X := {
    P := torsor ξ
    a := f
    equivariant := by
      intro T g x
      change p T (translate ξ g x) = g • p T x
      apply hom_ext_local U
      intro V t a
      rw [hp _ _ t a, ModObj.comp_smul, hp _ _ t a]
      exact mul_smul _ _ _ }
  refine ⟨A, taut ξ, ?_, ?_⟩
  · change p U (taut ξ) = m
    simpa only [taut, Category.id_comp, Cocycle.toFun_self, one_smul] using
      hp U (taut ξ) (𝟙 U) (𝟙 U)
  · intro V a b
    apply Family.ext
    funext W t c
    change (t ≫ ξ.toFun a b) * ξ.toFun (t ≫ b) c = ξ.toFun (t ≫ a) c
    rw [← ξ.naturality, ← ξ.cocycle]

end Langlands.Ngo.Counting.Realization
