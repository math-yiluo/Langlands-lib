import Langlands.Endoscopy.Weighted.GlobalTwistFibres
import Langlands.CategoryTheory.GroupoidPartitionProof

/-! # Point fibres with variable stabilizers -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory Langlands.GroupoidCardinality Langlands.Ngo.Nonstandard TwistAverage
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
universe u v

namespace PointFibres
variable {C : Type u} [Category.{v} C] (h : IsFinite C)
    {I J : Type*} (p : Weight C I) (a : J → I) (ha : Function.Injective a)

/-- Restrict to the labels in the image of an injection. -/
def inRange : ObjectProperty C := fun x => p.val x ∈ Set.range a

theorem finite_full (P : ObjectProperty C) (hC : IsFinite C) : IsFinite P.FullSubcategory where
  groupoid := by
    let := hC.groupoid
    exact isGroupoid_of_reflects_iso P.ι
  classes := by
    let := hC.classes
    exact Finite.of_injective _ P.ι.mapSkeleton_injective
  automorphisms x := by
    let := hC.automorphisms (P.ι.obj x)
    exact Finite.of_equiv _ P.fullyFaithfulι.homEquiv.symm

private abbrev atLabel (j : J) := {s : Skeleton C // p.val ((fromSkeleton C).obj s) = a j}

private def point (j : J) (s : atLabel p a j) : (inRange p a).FullSubcategory :=
  ⟨(fromSkeleton C).obj s.val, j, s.property.symm⟩

include ha in
private theorem complete_at : Function.Bijective
    (fun z : Σ j, atLabel p a j => toSkeleton (point p a z.1 z.2)) := by
  have hs (j) (s : atLabel p a j) :
      (inRange p a).ι.mapSkeleton.obj (toSkeleton (point p a j s)) = s.val :=
    ((inRange p a).ι.mapSkeleton_obj_toSkeleton _).trans (toSkeleton_fromSkeleton_obj s.val)
  constructor
  · rintro ⟨i,s⟩ ⟨j,t⟩ he
    have hst : s.val = t.val := (hs i s).symm.trans
      ((congrArg (inRange p a).ι.mapSkeleton.obj he).trans (hs j t))
    have hij := ha (s.property.symm.trans ((congrArg (fun r => p.val ((fromSkeleton C).obj r)) hst).trans
      t.property))
    subst j
    exact congrArg (Sigma.mk i) (Subtype.ext hst)
  · intro c
    let x := (fromSkeleton (inRange p a).FullSubcategory).obj c
    obtain ⟨j,hj⟩ := x.property
    have hp : p.val ((fromSkeleton C).obj (toSkeleton x.obj)) = a j :=
      (p.invariant (fromSkeletonToSkeletonIso x.obj).hom).trans hj.symm
    refine ⟨⟨j, toSkeleton x.obj, hp⟩, (inRange p a).ι.mapSkeleton_injective ?_⟩
    exact hs j ⟨_,hp⟩

/-- The actual full subgroupoid over the indicated labels with representatives
indexed by the original isomorphism classes at each label. -/
def restrict : PointFibres.{u,v} J := by
  let := h.classes
  exact { C := (inRange p a).FullSubcategory
          finite := finite_full _ h
          J := atLabel p a
          fintype := fun j => Fintype.ofFinite _
          rep := point p a
          complete := complete_at p a ha }

private theorem point_order (j) (s : atLabel p a j) :
    Nat.card (point p a j s ⟶ point p a j s) =
      Nat.card ((fromSkeleton C).obj s.val ⟶ (fromSkeleton C).obj s.val) :=
  Nat.card_congr (inRange p a).fullyFaithfulι.homEquiv

theorem mass_restrict (j : J) : (restrict h p a ha).mass j = weightedCard h (indicator p (a j)) := by
  let := h.classes
  let := Fintype.ofFinite (Skeleton C)
  let := Fintype.ofFinite (atLabel p a j)
  unfold mass
  change (∑ s : atLabel p a j, (1 : ℂ) / Nat.card (point p a j s ⟶ point p a j s)) = _
  simp only [point_order]
  unfold weightedCard
  simp only [indicator, ite_div, zero_div]
  rw [← Finset.sum_filter, Finset.sum_subtype _ (p := fun s => p.val ((fromSkeleton C).obj s) = a j)
    (by simp)]

/-- Full subgroupoid with a prescribed value of a label. -/
def fibre (i : I) : ObjectProperty C := fun x => p.val x = i

theorem fibre_card (i : I) :
    stableCard (finite_full (fibre p i) h) = weightedCard h (indicator p i) := by
  let b : Unit → I := fun _ => i
  have hb : Function.Injective b := Function.injective_of_subsingleton _
  have he : fibre p i = inRange p b := by
    funext x
    simp [fibre, inRange, b, eq_comm]
  rw [he]
  change (restrict h p b hb).card = _
  rw [card_eq_sum]
  simp only [mass_restrict, Fintype.sum_unique, b]

variable {S : Type*} {T : S → Type*} (w : Weight C (Σ l, T l))

/-- The first coordinate of a dependent label is still invariant along arrows. -/
def first : Weight C S where
  val x := (w.val x).1
  invariant f := congrArg Sigma.fst (w.invariant f)

theorem card_restrict_sigma (l : S) [Fintype (T l)] :
    (restrict h w (Sigma.mk l) sigma_mk_injective).card = weightedCard h (indicator (first w) l) := by
  rw [card_eq_sum]
  simp_rw [mass_restrict]
  let := h.classes
  let := Fintype.ofFinite (Skeleton C)
  unfold weightedCard
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_div]
  apply congrArg (· / _)
  simp only [indicator, first]
  suffices ∀ z : Σ l, T l, (∑ t : T l, @ite ℂ (z = ⟨l,t⟩) (Classical.propDecidable _) 1 0) =
      @ite ℂ (z.1 = l) (Classical.propDecidable _) 1 0 from this (w.val ((fromSkeleton C).obj s))
  rintro ⟨i,t⟩
  by_cases hi : i = l
  · subst i
    simp
  · have hn (u : T l) : (⟨i,t⟩ : Σ l, T l) ≠ ⟨l,u⟩ := fun e => hi (congrArg Sigma.fst e)
    simp [hn,hi]

/-- Retain the label on each of `n` copies. -/
def copied (n : ℕ) : Weight (copies n C) I :=
  p.pullback (_root_.CategoryTheory.Prod.snd _ _)

theorem copied_mass (n : ℕ) (i : I) :
    weightedCard (finite_copies n h) (indicator (copied p n) i) =
      (n : ℂ) * weightedCard h (indicator p i) := by
  have hn : stableCard (finiteDiscrete (Fin n)) = (n : ℂ) := by
    rw [stableCard_discrete, Nat.card_fin]
  rw [← hn]
  simpa only [stableCard, Weight.prod, one_mul, indicator, copied, Weight.pullback,
    _root_.CategoryTheory.Prod.snd] using weightedCard_prod
    (finiteDiscrete (Fin n)) h (⟨fun _ => (1 : ℂ), fun _ => rfl⟩) (indicator p i)

/-- Points at a fixed first coordinate, with multiplicity `n`. -/
def slice (n : ℕ) (l : S) : PointFibres.{u,v} (T l) :=
  restrict (finite_copies n h) (copied w n) (Sigma.mk l) sigma_mk_injective

theorem slice_mass (n : ℕ) (l : S) (i : T l) :
    (slice h w n l).mass i = (n : ℂ) * weightedCard h (indicator w ⟨l,i⟩) := by
  rw [slice, mass_restrict, copied_mass]

theorem slice_card (n : ℕ) (l : S) [Fintype (T l)] :
    (slice h w n l).card = (n : ℂ) * weightedCard h (indicator (first w) l) := by
  rw [slice, card_restrict_sigma]
  exact copied_mass h (first w) n l

end PointFibres
end Langlands.Endoscopy.Weighted
