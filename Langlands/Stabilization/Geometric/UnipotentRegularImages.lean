import Langlands.Stabilization.Geometric.UnipotentRegularMass
import Langlands.Endoscopy.Global.JointConjugacy

/-! # Transfer to a fixed ambient regular row -/

noncomputable section
open Langlands.Global Langlands.Endoscopy.Global
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.RegularOrbit.TransferRow

variable {F : Type} [Field F] [NumberField F] {A B C D : PlaceTests F}
    {a : A.Source} {b : B.Target} {c : C.Source} {d : D.Target}
    {M : PlaceMatching a b} {N : PlaceMatching c d} {v : Place F}
    {q : (M.locus v).regular} {z : (N.locus v).regular}

open LocalTestData

/-- A correspondence of matching points on rational classes. Only points
matching the fixed row need have a strongly regular ambient lift. -/
structure OrbitMap (N : PlaceMatching c d) (M : PlaceMatching a b) (v : Place F)
    (z : (N.locus v).regular) (q : (M.locus v).regular) where
  lift : ∀ p, (N.locus v).image z.val p → (A v).Index
  image : ∀ p hp, (M.locus v).image q.val (lift p hp)
  classes : ∀ p hp s hs, Conjugate (lift p hp) (lift s hs) ↔ Conjugate p s
  covers : ∀ x, (M.locus v).image q.val x → ∃ p hp, Conjugate (lift p hp) x

namespace OrbitMap

def refl (M : PlaceMatching a b) (v : Place F) (q : (M.locus v).regular) :
    OrbitMap M M v q q where
  lift p _ := p
  image _ hp := hp
  classes _ _ _ _ := Iff.rfl
  covers x hx := ⟨x,hx,Conjugate.refl x⟩

variable (J : OrbitMap N M v z q)

theorem representative (p : (C v).Index) (hp : (N.locus v).image z.val p) :
    ∃ x : ↥(M.classes v q).reps, Conjugate x.val (J.lift p hp) := by
  obtain ⟨x,hx,he⟩ := (M.classes v q).covers _ (J.image p hp)
  exact ⟨⟨x,hx⟩,he⟩

def rep (p : (C v).Index) (hp : (N.locus v).image z.val p) : ↥(M.classes v q).reps :=
  (J.representative p hp).choose

theorem conj (p : (C v).Index) (hp : (N.locus v).image z.val p) :
    Conjugate (J.rep p hp).val (J.lift p hp) := (J.representative p hp).choose_spec

/-- `none` records points off the row, also when the ambient transversal is empty. -/
def label (p : (C v).Index) : Option ↥(M.classes v q).reps :=
  if h : (N.locus v).image z.val p then some (J.rep p h) else none

theorem label_eq (p : (C v).Index) (hp : (N.locus v).image z.val p) :
    J.label p = some (J.rep p hp) := dite_eq_left hp

theorem eq_iff (p : (C v).Index) (hp : (N.locus v).image z.val p)
    (s : (C v).Index) (hs : (N.locus v).image z.val s) :
    J.label p = J.label s ↔ Conjugate p s := by
  rw [J.label_eq p hp,J.label_eq s hs,Option.some.injEq,← J.classes p hp s hs]
  constructor
  · intro h
    have he := J.conj p hp
    rw [h] at he
    exact he.symm.trans (J.conj s hs)
  · intro h
    exact Subtype.ext ((M.classes v q).unique _ (J.rep p hp).property _ (J.rep s hs).property
      ((J.conj p hp).trans (h.trans (J.conj s hs).symm)))

def ambientFactor (M : PlaceMatching a b) (v : Place F) (q : (M.locus v).regular) :
    Option ↥(M.classes v q).reps → ℂ
  | none => 0
  | some x => (M.factors v).Δ q x.val

theorem onto (x : ↥(M.classes v q).reps) :
    ∃ p, (N.locus v).image z.val p ∧ J.label p = some x := by
  obtain ⟨p,hp,he⟩ := J.covers _ ((M.classes v q).in_image x.val x.property)
  refine ⟨p,hp,?_⟩
  rw [J.label_eq p hp,Option.some.injEq]
  exact Subtype.ext ((M.classes v q).unique _ (J.rep p hp).property _ x.property
    ((J.conj p hp).trans he))

def alignment (k : (C v).Index → ℂ) (t : ℂ) (r : ℂˣ)
    (h : ∀ p hp, t * ((N.factors v).Δ z p * k p) =
      (r : ℂ) * (M.factors v).Δ q (J.lift p hp)) :
    Alignment N v z (ambientFactor M v q) r where
  index := J.label
  source := k
  target := t
  classes := J.eq_iff
  covers i hi := by
    cases i with
    | none => exact (hi rfl).elim
    | some x => exact J.onto x
  factors p hp := by
    rw [J.label_eq p hp,ambientFactor,(M.factors v).invariant q _ _ (J.conj p hp)]
    exact h p hp

def ambientOrbital (M : PlaceMatching a b) (v : Place F) (q : (M.locus v).regular)
    (f : (A v).Test) : Option ↥(M.classes v q).reps → ℂ
  | none => 0
  | some x => (a.atPlace v).orbital x.val f

theorem orbital_label (p : (C v).Index) (hp : (N.locus v).image z.val p) (f : (A v).Test) :
    ambientOrbital M v q f (J.label p) = (a.atPlace v).orbital (J.lift p hp) f := by
  rw [J.label_eq p hp,ambientOrbital,(a.atPlace v).orbital_conj (J.conj p hp)]

variable {Q : InfiniteData.regular (fun w => M.locus (.inl w))}
    {Z : InfiniteData.regular (fun w => N.locus (.inl w))}

def ambientJoint (M : PlaceMatching a b) (Q : InfiniteData.regular (fun w => M.locus (.inl w)))
    (f : A.infinite.Test)
    (i : ∀ w, Option ↥(M.classes (.inl w) (InfiniteData.localRow Q w)).reps) : ℂ :=
  if h : ∀ w, (i w).isSome then
    a.joint.orbital (fun w => ((i w).get (h w)).val) f
  else 0

theorem joint_label
    (L : ∀ w, OrbitMap N M (.inl w) (InfiniteData.localRow Z w) (InfiniteData.localRow Q w))
    (p : C.infinite.Index) (hp : ∀ w, (N.locus (.inl w)).image (Z.val w) (p w))
    (f : A.infinite.Test) :
    ambientJoint M Q f (fun w => (L w).label (p w)) =
      a.joint.orbital (fun w => (L w).lift (p w) (hp w)) f := by
  have he : (fun w => (L w).label (p w)) =
      fun w => some ((L w).rep (p w) (hp w)) := funext fun w => (L w).label_eq _ (hp w)
  have hh : ∀ w, (some ((L w).rep (p w) (hp w))).isSome = true := fun _ => rfl
  rw [he,ambientJoint,dite_eq_left hh]
  have hc : InfiniteData.Conjugate (A := A.infinite) (fun w => ((L w).rep (p w) (hp w)).val)
      (fun w => (L w).lift (p w) (hp w)) := fun w => (L w).conj _ (hp w)
  exact congrArg (fun l : A.infinite.Test →ₗ[ℂ] ℂ => l f) (a.joint.orbital_conj hc).symm

end OrbitMap
end Langlands.Stabilization.Geometric.RegularOrbit.TransferRow
