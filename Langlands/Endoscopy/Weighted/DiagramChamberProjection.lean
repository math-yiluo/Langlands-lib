import Langlands.Endoscopy.Weighted.DiagramReflectionWall

/-! # Pulling a common chamber back to absolute pinning sections -/
noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard Principal WeylCup DiagramRootSymmetry
open scoped Classical

namespace RootOrientation
variable {Λ H I B : Type*} [Group Λ] [Group H]
  (r : RootOrientation Λ I) {o : RootOrientation H B} {pull : Λ →* H}

/-- The new sign, on arbitrary roots in the original coordinates. -/
def switched (b : r.pos → Bool) (i : I) : Bool := xor (r.negative i) (b (r.select i))

@[simp] theorem switched_val (b : r.pos → Bool) (i : r.pos) : r.switched b i.val = b i := by
  simp [switched,negative,i.property]

namespace Projection
variable {r} (p : r.Projection o pull) {b : r.pos → Bool} {l : H}
  (hl : ∀ j, o.negative (o.act l j) = r.switched b (p.index j))

include hl in
theorem switched_select (j : B) : o.signs.neg l⁻¹ (o.select j) = b (r.select (p.index j)) := by
  have he : o.negative j = r.negative (p.index j) := by simp only [negative,p.positive]
  have h := hl j
  rw [o.negative_act,he,switched] at h
  change o.negative (o.act (l⁻¹)⁻¹ (o.select j).val) = _
  rw [inv_inv]
  cases e : r.negative (p.index j)
  · simpa only [e,Bool.false_xor] using h
  · simpa only [e,Bool.true_xor,Bool.not_not] using congrArg Bool.not h

include hl in
theorem conjugate_neg (h : Λ) (j : o.pos) :
    o.signs.neg (l * pull h * l⁻¹) (o.select (o.act l j.val)) =
      (r.signs.reorient b).neg h (p.positiveIndex j) := by
  let k := l * pull h * l⁻¹
  have hk : k⁻¹ * l = l * pull h⁻¹ := by unfold k; rw [map_inv]; group
  have hs := o.negative_act k⁻¹ (o.act l j.val)
  rw [← Equiv.Perm.mul_apply,← map_mul,hk,map_mul,Equiv.Perm.mul_apply,hl,p.equiv,hl] at hs
  have hx : p.index j.val = (p.positiveIndex j).val := rfl
  rw [hx,r.switched_val] at hs
  change xor (r.signs.neg h (p.positiveIndex j)) (b (r.signs.back h (p.positiveIndex j))) =
    xor (b (p.positiveIndex j)) (o.signs.neg k (o.select (o.act l j.val))) at hs
  rw [RootSigns.reorient_neg,hs]
  cases b (p.positiveIndex j) <;> simp [k]

variable [Fintype B] {T : Type*} [CommGroup T] {G J : Type*} [Group G] [Group J]
  [MulDistribMulAction H G] [MulDistribMulAction Λ J] {t : B → T} {j : T →* G} {word : H → G}
  (d : o.signs.Section (fun i => t i.val) j word)
  (m : G →* J) (hm : ∀ h x, m (pull h • x) = h • m x)
  {n : Λ → J} (hn : ∀ h, m (word (pull h)) = n h)

include hl in
theorem chamber : (p.restriction d m hm hn).Chamber b l := by
  constructor
  · intro i
    change ↥o.pos at i
    change o.signs.neg l⁻¹ i = b (p.positiveIndex i)
    have he := p.switched_select hl i.val
    rw [o.select_val,show p.index i.val = (p.positiveIndex i).val from rfl,r.select_val] at he
    exact he
  · intro g i
    change ↥o.pos at i
    change o.signs.neg l⁻¹ (o.signs.back (pull g) i) = b (r.signs.back g (p.positiveIndex i))
    rw [o.back,← map_inv,p.switched_select hl,p.equiv]
    rfl

end Projection
end RootOrientation

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G}
  {Λ : Type} [Group Λ] {a : DiagramRootSymmetry C Λ}
  {h : Λ} {i : a.Pos} (w : a.AdjacentChamber h i)

namespace DiagramRootSymmetry.AdjacentChamber

theorem switched (r : Roots C) : a.orientation.switched w.signs r = true ↔ ¬0 < r.val w.y := by
  by_cases hr : r ∈ a.orientation.pos
  · have hx : r.val w.y ≠ 0 := w.regular ⟨r,hr⟩
    simp only [RootOrientation.switched,RootOrientation.negative,RootOrientation.select,
      hr,not_true_eq_false,decide_false,Bool.false_xor,dite_true,signs,decide_eq_true_eq]
    omega
  · simp only [RootOrientation.switched,RootOrientation.negative,RootOrientation.select,
      hr,not_false_eq_true,decide_true,Bool.true_xor,dite_false,signs,Bool.not_eq_true',
      decide_eq_false_iff_not]
    change ¬(-r.val) w.y < 0 ↔ _
    rw [LinearMap.neg_apply,neg_lt_zero]

end DiagramRootSymmetry.AdjacentChamber

namespace AbsoluteWord
variable {J : Type*} [Group J] [MulDistribMulAction Λ J] {I : Type} {n : Λ → J}
  (u : AbsoluteWord I n)

/-- A lift in the absolute action group carrying the chamber of the
regular cocharacter into the original positive system. -/
structure ChamberLift where
  projection : a.orientation.Projection u.o u.pull
  l : u.L
  positive : ∀ j, u.o.act l j ∈ u.o.pos ↔ 0 < (projection.index j).val w.y

namespace ChamberLift
variable {w u} (d : ChamberLift w u)

theorem sign (j : I) : u.o.negative (u.o.act d.l j) =
    a.orientation.switched w.signs (d.projection.index j) := by
  apply Bool.eq_iff_iff.mpr
  rw [w.switched,RootOrientation.negative,decide_eq_true_eq,d.positive]

theorem inversions (j : u.o.pos) :
    u.o.signs.neg (d.l * u.pull h * d.l⁻¹) (u.o.select (u.o.act d.l j.val)) = true ↔
      d.projection.positiveIndex j = i := by
  rw [d.projection.conjugate_neg d.sign, w.single]

theorem chamber [Fintype I] {t : I → u.U} (ht : u.Law t) :
    (d.projection.restriction (t := t) ht u.m u.equiv u.agrees).Chamber w.signs d.l :=
  d.projection.chamber d.sign ht u.m u.equiv u.agrees

end ChamberLift
end AbsoluteWord
end Langlands.Endoscopy.Weighted
