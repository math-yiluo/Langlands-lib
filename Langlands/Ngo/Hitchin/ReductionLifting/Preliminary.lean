import Langlands.Ngo.Hitchin.ReductionLifting.InitialFrame

/-! # The preliminary transition on the double overlap -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits hiding pair
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open Langlands.GroupScheme.FppfTorsor.Excision hiding base

namespace Langlands.Ngo.Hitchin.ReductionLifting.ReducedFrame
open Cover

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

variable {S : Scheme.{u}} {U V Y Y₀ T Z : Over S} {J K : GroupScheme S}
  {D : Param.{u}} {s : Y.left ⟶ Spec D.C} {t : Y₀ ⟶ Y} {a : U ⟶ Y}
  {P₀ : Fiber J Y₀} {Q : Fiber K Y} {i : J ⟶ K} (p : ReducedFrame D s t P₀ a)

lemma vanishes_of_eq {u v : Z ⟶ U} (h : u ≫ a = v ≫ a)
    (hv : D.Vanishes (v.left ≫ a.left ≫ s)) : D.Vanishes (u.left ≫ a.left ≫ s) := by
  rwa [← Category.assoc, ← Over.comp_left, h, Over.comp_left, Category.assoc]

/-- A transition has both prescribed effects on the two frames. -/
structure Compatible (i : J ⟶ K) (q : U ⟶ total Q) (r : Transition a J) : Prop where
  image : ∀ ⦃Z : Over S⦄ (u v : Z ⟶ U) (h : u ≫ a = v ≫ a),
    act Q (r.val u v h ≫ i.hom.hom) (v ≫ q) = u ≫ q
  red : ∀ ⦃Z : Over S⦄ (u v : Z ⟶ U) (h : u ≫ a = v ≫ a) (hu hv),
    act P₀ (r.val u v h) (p.pt v hv) = p.pt u hu

variable {p} {q : U ⟶ total Q} {r : Transition a J}

def Compatible.problem (H : p.Compatible i q r) : Problem D s i a where
  e := r
  image _ u v w h k := triangle Q (H.image u v h) (H.image v w k) (H.image u w (h.trans k))
  red _ u v w h k hw := by
    have hv := vanishes_of_eq k hw
    have hu := vanishes_of_eq h hv
    exact triangle P₀ (H.red u v h hu hv) (H.red v w k hv hw) (H.red u w (h.trans k) hu hw)

variable (p) (F : total P₀ ⟶ total Q)

private lemma reduced_transition [Mono t] (hf : Equivariance i P₀ Q F) (hq : p.Extends F q)
    (k : Pair a ⟶ K.X) (hk : Frames a Q q k) (u v : Z ⟶ U) (h : u ≫ a = v ≫ a)
    (hu : D.Vanishes (u.left ≫ a.left ≫ s)) (hv : D.Vanishes (v.left ≫ a.left ≫ s)) :
    ∃ x : Z ⟶ J.X, x ≫ i.hom.hom = pair a u v h ≫ k ∧ act P₀ x (p.pt v hv) = p.pt u hu := by
  have he : p.pt v hv ≫ π P₀ = p.pt u hu ≫ π P₀ := by
    apply (cancel_mono t).mp
    rw [Category.assoc, Category.assoc, p.proj_eq, p.proj_eq, h]
  obtain ⟨x, hx, _⟩ := transitive P₀ _ _ he
  refine ⟨x, free Q (v ≫ q) ?_, hx⟩
  rw [hk u v h, ← hq v hv, ← hf, hx, hq]

private lemma preliminary [Mono t] [Smooth i.hom.hom.left] [IsAffine (Pair a).left]
    (hf : Equivariance i P₀ Q F) (hq : p.Extends F q) (k : Pair a ⟶ K.X) (hk : Frames a Q q k) :
    ∃ e : Pair a ⟶ J.X, e ≫ i.hom.hom = k ∧
      ∀ ⦃Z : Over S⦄ (u v : Z ⟶ U) (h : u ≫ a = v ≫ a) (hu hv),
        act P₀ (pair a u v h ≫ e) (p.pt v hv) = p.pt u hu := by
  let b := (base a).left ≫ s
  let j := D.inc (Pair a) b
  have hu : D.Vanishes ((j ≫ p₁ a).left ≫ a.left ≫ s) := by
    simpa only [b, base, Over.comp_left, Category.assoc, j] using D.vanishes_inc (Pair a) b
  have h : (j ≫ p₁ a) ≫ a = (j ≫ p₂ a) ≫ a := by rw [Category.assoc j, Category.assoc j, p₂_base]
  have hv := vanishes_of_eq h.symm hu
  obtain ⟨x, hx, hp⟩ := p.reduced_transition F hf hq k hk _ _ h hu hv
  rw [← as_pair a j rfl rfl h] at hx
  obtain ⟨e, he, hje⟩ := D.lift b i.hom.hom k x hx
  refine ⟨e, he, ?_⟩
  intro Z u v huv hu' hv'
  let z := pair a u v huv
  have hz : D.Vanishes (z.left ≫ b) := by
    change D.Vanishes (z.left ≫ (base a).left ≫ s)
    rw [← Category.assoc, ← Over.comp_left, base, ← Category.assoc z,
      show z ≫ p₁ a = u from pullback.lift_fst _ _ _, Over.comp_left, Category.assoc]
    exact hu'
  obtain ⟨w, hw⟩ := D.factors (a := z) (u := b) hz
  have hwu : w ≫ j ≫ p₁ a = u := by rw [← Category.assoc, show w ≫ j = z from hw]; exact pullback.lift_fst _ _ _
  have hwv : w ≫ j ≫ p₂ a = v := by rw [← Category.assoc, show w ≫ j = z from hw]; exact pullback.lift_snd _ _ _
  have hw₁ : D.Vanishes ((w ≫ j ≫ p₁ a).left ≫ a.left ≫ s) := by rw [hwu]; exact hu'
  have hw₂ : D.Vanishes ((w ≫ j ≫ p₂ a).left ≫ a.left ≫ s) := by rw [hwv]; exact hv'
  have hwx : w ≫ x = z ≫ e := by rw [← hje, ← Category.assoc, hw]
  have H := congrArg (w ≫ ·) hp
  rw [← act_comp, hwx, p.nat w _ hv hw₂, p.nat w _ hu hw₁] at H
  simpa only [hwu, hwv] using H

/-- Lift the transition of the image frame on the double overlap, prescribing its
value on the reduction by the original frame. -/
theorem exists_compatible [Mono t] [Smooth i.hom.hom.left] [IsAffine U.left] [Y.left.IsSeparated]
    (hf : Equivariance i P₀ Q F) (hq : p.Extends F q) (he : q ≫ π Q = a) :
    ∃ r, p.Compatible i q r := by
  have : IsAffine (Pair a).left := affine_pb a a
  obtain ⟨k, hk⟩ := exists_transition a Q q he
  obtain ⟨e, h, hr⟩ := p.preliminary F hf hq k hk
  refine ⟨Transition.ofHom a e, ?_, hr⟩
  intro Z u v huv
  change act Q ((pair a u v huv ≫ e) ≫ i.hom.hom) (v ≫ q) = u ≫ q
  rw [Category.assoc, h, hk u v huv]

end Langlands.Ngo.Hitchin.ReductionLifting.ReducedFrame
