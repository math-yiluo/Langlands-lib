import Langlands.GroupScheme.TorsorExcisionRepresent
import Langlands.AlgebraicGeometry.Morphisms.FppfLocalAtTarget
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import Langlands.AlgebraicGeometry.Morphisms.FpqcFiniteDescent

/-! # Evaluation on each piece of the square -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.GroupScheme.FppfTorsor.Excision

variable {S : Scheme.{u}} {G : GroupScheme S} {U K D T W X Y : Over S} {i : K ⟶ U} {j : K ⟶ D}
    {B : Patch G i j} {P : Fiber G Y}

/-- Data for either projection of a compatible family. -/
structure Leg (B : Patch G i j) (P : Fiber G Y) where
  get : ∀ {T : Over S}, Family B T → Values P T
  res : ∀ {T W : Over S} (x : Family B T) (t : W ⟶ T), get (x.res t) = (get x).res t
  translate : ∀ {T : Over S} (x : Family B T) (g : T ⟶ G.X),
    get (x.translate g) = (get x).translate g
  inj : ∀ {T : Over S} (a : T ⟶ Y) {x y : Family B T}, (get x).eval a = (get y).eval a → x = y
  onto : ∀ {T : Over S} (a : T ⟶ Y) (p : T ⟶ total P), p ≫ π P = a → ∃ x, (get x).eval a = p

def legP (s : Square i j) (B : Patch G i j) : Leg B B.P where
  get := Family.p
  res _ _ := rfl
  translate _ _ := rfl
  inj a := Family.ext_p s a
  onto a p _ := ⟨fromP s p, eval_fromP s p a⟩

def legQ (s : Square i j) (B : Patch G i j) : Leg B B.Q where
  get := Family.q
  res _ _ := rfl
  translate _ _ := rfl
  inj a := Family.ext_q s a
  onto _ q e := ⟨fromQ s q, eval_fromQ s q e⟩

def baseMap {Y : Over S} (Z : Over Y.left) : (Over.map Y.hom).obj Z ⟶ Y :=
  Over.homMk Z.hom rfl

def original (X Y : Over S) : (Over.map Y.hom).obj ((Over.pullback Y.hom).obj X) ⟶ X :=
  Over.homMk (pullback.fst X.hom Y.hom) pullback.condition

namespace Leg

variable (L : Leg B P) (E : (families B).RepresentableBy X)

def ev (t : T ⟶ X) (a : T ⟶ Y) : T ⟶ total P := (L.get (E.homEquiv t)).eval a

@[simp] lemma ev_π (t : T ⟶ X) (a : T ⟶ Y) : L.ev E t a ≫ π P = a := Values.liesOver ..

lemma ev_nat (t : T ⟶ X) (a : T ⟶ Y) (f : W ⟶ T) :
    f ≫ L.ev E t a = L.ev E (f ≫ t) (f ≫ a) := by
  rw [ev, ev, E.homEquiv_comp]
  change _ = (L.get (Family.res (E.homEquiv t) f)).eval _
  rw [L.res, Values.eval_res, Values.eval_nat]

def map : (Over.pullback Y.hom).obj X ⟶ P.X :=
  let a := baseMap (Y := Y) ((Over.pullback Y.hom).obj X)
  Over.homMk (L.ev E (original X Y) a).left
    (congrArg (fun f => f.left) (L.ev_π E (original X Y) a))

lemma map_eval (t : T ⟶ (Over.map Y.hom).obj ((Over.pullback Y.hom).obj X)) :
    t ≫ (Over.map Y.hom).map (L.map E) =
      L.ev E (t ≫ original X Y) (t ≫ baseMap (Y := Y) _) := by
  rw [← ev_nat]; rfl

lemma map_points {Z : Over Y.left} (t : Z ⟶ (Over.pullback Y.hom).obj X) :
    (Over.map Y.hom).map (t ≫ L.map E) =
      L.ev E (((Over.mapPullbackAdj Y.hom).homEquiv Z X).symm t) (baseMap (Y := Y) Z) := by
  have e : (Over.map Y.hom).map t ≫ baseMap (Y := Y) _ = baseMap (Y := Y) Z :=
    Over.OverMorphism.ext (Over.w t)
  rw [Functor.map_comp, map_eval, e]; rfl

instance map_isIso : IsIso (L.map E) := by
  apply isIso_of_yoneda_map_bijective
  intro Z
  let d := ((Over.mapPullbackAdj Y.hom).homEquiv Z X).symm
  constructor
  · intro t t' he
    apply d.injective
    apply E.homEquiv.injective
    apply L.inj (baseMap (Y := Y) Z)
    change L.ev E (d t) _ = L.ev E (d t') _
    rw [← map_points, ← map_points, show t ≫ L.map E = t' ≫ L.map E from he]
  · intro p
    obtain ⟨x,hx⟩ := L.onto (baseMap (Y := Y) Z) ((Over.map Y.hom).map p)
      (Over.OverMorphism.ext (Over.w p))
    obtain ⟨t,ht⟩ := d.surjective (E.homEquiv.symm x)
    refine ⟨t, ?_⟩
    have he := L.map_points E t
    rw [ev, show _ = _ from ht, Equiv.apply_symm_apply, hx] at he
    exact Over.OverMorphism.ext (congrArg (fun f => f.left) he)

end Leg


lemma Leg.transfer (L : Leg B P) (E : (families B).RepresentableBy X)
    (R : MorphismProperty Scheme.{u}) [R.RespectsIso] (h : R P.X.hom) :
    R (pullback.snd X.hom Y.hom) := by
  have : IsIso (L.map E).left := (Over.forget Y.left).map_isIso (L.map E)
  change R ((Over.pullback Y.hom).obj X).hom
  rw [← Over.w (L.map E), R.cancel_left_of_respectsIso]
  exact h

lemma descend (s : Square i j) (E : (families B).RepresentableBy X)
    (R : MorphismProperty Scheme.{u}) [IsZariskiLocalAtTarget R] [R.IsStableUnderBaseChange]
    [R.DescendsAlong (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)]
    (hp : R B.P.X.hom) (hq : R B.Q.X.hom) : R X.hom := by
  have := s.opn
  have := s.et
  have := Langlands.AlgebraicGeometry.FppfLocal.isLocalAtTarget_fppfPrecoverage R
  have : Precoverage.HasPullbacks Scheme.fppfPrecoverage.{u} :=
    inferInstanceAs (Precoverage.HasPullbacks (Scheme.precoverage (@Flat ⊓ @LocallyOfFinitePresentation)))
  let V : Bool → Over S := fun b => if b then U else D
  let c : S.Cover Scheme.fppfPrecoverage := Scheme.Cover.mkOfCovers
    (P := @Flat ⊓ @LocallyOfFinitePresentation) Bool (fun b => (V b).left) (fun b => (V b).hom)
    (by
      intro x
      rcases covered s x with ⟨y,hy⟩ | ⟨y,hy⟩
      · exact ⟨true,y,hy⟩
      · exact ⟨false,y,hy⟩)
    (by
      intro b; cases b
      · exact ⟨inferInstanceAs (Flat D.hom), inferInstanceAs (LocallyOfFinitePresentation D.hom)⟩
      · exact ⟨inferInstanceAs (Flat U.hom), inferInstanceAs (LocallyOfFinitePresentation U.hom)⟩)
  apply MorphismProperty.IsLocalAtTarget.of_zeroHypercover c
  intro b
  change Bool at b
  cases b
  · exact (legQ s B).transfer E R hq
  · exact (legP s B).transfer E R hp

section Realization

variable (s : Square i j) (L : Leg B P) (E : (families B).RepresentableBy X)
    [Flat X.hom] [LocallyOfFinitePresentation X.hom] [Surjective X.hom]

abbrev realized := (action s B).realize E

include s in
lemma Leg.ev_smul (g : T ⟶ G.X) (x : T ⟶ (realized s E).X) (a : T ⟶ Y) :
    L.ev E (g • x) a = act P g (L.ev E x a) := by
  rw [Leg.ev, (action s B).realize_smul E]
  change (L.get (Family.translate (E.homEquiv x) g)).eval a = _
  rw [L.translate, Values.translate_eval]; rfl

def Leg.arrow : (realized s E).pullback Y.hom ⟶ P where
  iso := asIso (L.map E)
  equivariant := by
    intro Z g x
    have he := (realized s E).pullbackPointsEquiv_smul Y.hom Z g x
    have hm : (Over.map Y.hom).map ((g • x) ≫ L.map E) =
        act P (baseChangePointsEquiv Y.hom G Z g) ((Over.map Y.hom).map (x ≫ L.map E)) := by
      rw [L.map_points E, L.map_points E]
      change L.ev E ((realized s E).pullbackPointsEquiv Y.hom Z (g • x)) _ =
        act P _ (L.ev E ((realized s E).pullbackPointsEquiv Y.hom Z x) _)
      rw [he, L.ev_smul s E]
    have hh := act_left P (baseChangePointsEquiv Y.hom G Z g) ((Over.map Y.hom).map (x ≫ L.map E))
      (𝟙 Z.left) g (x ≫ L.map E) (Category.id_comp _).symm (Category.id_comp _).symm
    exact Over.OverMorphism.ext ((congrArg (fun f => f.left) hm).trans (hh.trans (Category.id_comp _)))

end Realization

end Langlands.GroupScheme.FppfTorsor.Excision
