import Langlands.Endoscopy.Weighted.DiagramPointBlock

/-! # The adjacent pairs along a multipliable direction -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.DiagramAmbient
open Nonstandard DiagramRootSymmetry
open scoped Classical

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G} [Fintype D.I]
  (hb : T.θ.indexEquiv '' D.simple = D.simple) {r : Roots C}

/-- Choose an ordering of the two summands of each highest root.
No invariance of the order under the twist is required. -/
structure WallPairs (C : DiagramAmbient P H G) (r : Roots C) where
  multiple : C.multiple r
  leg : C.highestLifts r → Bool → D.I
  restrict : ∀ j b, diagramRestriction C (leg j b) = r.val
  root : ∀ j, D.datum.root j.val = D.datum.root (leg j false) + D.datum.root (leg j true)
  coroot : ∀ j, D.datum.coroot j.val = D.datum.coroot (leg j false) + D.datum.coroot (leg j true)

namespace WallPairs

def ofMultiple (hb : T.θ.indexEquiv '' D.simple = D.simple) (hm : C.multiple r) : WallPairs C r := by
  have hd (j : C.highestLifts r) : j.val ∈ C.doubles r := by
    have he : C.highestLifts r = C.doubles r := ite_eq_left hm
    rw [← he]; exact j.property
  choose f hf using (show ∀ j : C.highestLifts r, ∃ x : D.I, diagramRestriction C x = r.val ∧
    ∃ y, diagramRestriction C y = r.val ∧ D.datum.root j.val = D.datum.root x + D.datum.root y ∧
      D.datum.coroot j.val = D.datum.coroot x + D.datum.coroot y from by
    intro j
    obtain ⟨k,_,hk⟩ := r.property
    obtain ⟨x,y,hx,hy,_,hr,hc⟩ := C.double_fibre_pair hb (i := k) (j := j.val)
      (by rw [hk]; exact C.mem_doubles.mp (hd j))
    exact ⟨x,hx.trans hk,y,hy.trans hk,hr,hc⟩)
  choose g hg using fun j => (hf j).2
  exact ⟨hm,fun j b => if b then g j else f j,fun j b => by
    cases b; exact (hf j).1; exact (hg j).1,fun j => (hg j).2.1,fun j => (hg j).2.2⟩

variable (d : WallPairs C r) (j k : C.highestLifts r) (b c : Bool)

theorem root_add : D.datum.root j.val = D.datum.root (d.leg j b) + D.datum.root (d.leg j (!b)) := by
  cases b
  · exact d.root j
  · exact (d.root j).trans (add_comm _ _)

theorem coroot_add : D.datum.coroot j.val = D.datum.coroot (d.leg j b) + D.datum.coroot (d.leg j (!b)) := by
  cases b
  · exact d.coroot j
  · exact (d.coroot j).trans (add_comm _ _)

include hb

theorem adjacent : D.datum.pairing (d.leg j (!b)) (d.leg j b) = -1 :=
  C.pairing_of_fibre_sum hb ((d.restrict j _).trans (d.restrict j _).symm) (d.root_add j b)

theorem distinct : d.leg j (!b) ≠ d.leg j b := by
  intro e
  have h := d.adjacent hb j b
  rw [e,D.datum.pairing_same] at h
  contradiction

private theorem neighbour {u : D.I} (hu : diagramRestriction C u = r.val)
    (hp : D.datum.pairing u (d.leg j b) = -1) : u = d.leg j (!b) :=
  C.neighbour_unique hb (C.mem_fibre.mpr (hu.trans (d.restrict j b).symm))
    (C.mem_fibre.mpr ((d.restrict j _).trans (d.restrict j b).symm)) hp (d.adjacent hb j b)

theorem leg_injective (he : d.leg j b = d.leg k c) : j = k ∧ b = c := by
  have e := d.neighbour hb k c (d.restrict j (!b)) (by rw [← he]; exact d.adjacent hb j b)
  have hj : j = k := by
    apply Subtype.ext
    apply D.datum.root.injective
    rw [d.root_add j b,d.root_add k c,he,e]
  refine ⟨hj,?_⟩
  subst k
  by_contra hn
  have : b = !c := by cases b <;> cases c <;> simp_all
  rw [this] at he
  exact d.distinct hb j c he

theorem orthogonal (hne : j ≠ k) : D.datum.pairing (d.leg j b) (d.leg k c) = 0 := by
  have h : d.leg j b ≠ d.leg k c := fun e => hne (d.leg_injective hb j k b c e).1
  have e := (d.restrict j b).trans (d.restrict k c).symm
  by_contra ha
  have hp : D.datum.pairing (d.leg j b) (d.leg k c) = -1 := by
    have := C.fibre_pairing_ge hb e h
    have := C.fibre_pairing_nonpos hb e h
    omega
  exact hne (d.leg_injective hb j k b (!c) (d.neighbour hb k c (d.restrict j b) hp)).1

theorem legs {u v : D.I} (hu : diagramRestriction C u = r.val) (hv : diagramRestriction C v = r.val)
    (he : D.datum.root j.val = D.datum.root u + D.datum.root v) :
    ∃ l : Bool, u = d.leg j l ∧ v = d.leg j (!l) := by
  obtain ⟨x,_,hx⟩ := r.property
  have hd : ∀ y, diagramRestriction C j.val y = 2 * diagramRestriction C x y := by
    rw [hx]
    apply C.mem_doubles.mp
    have ee : C.highestLifts r = C.doubles r := ite_eq_left d.multiple
    rw [← ee]; exact j.property
  have h₁ : u ∈ C.parts x j.val := C.mem_parts.mpr ⟨C.mem_fibre.mpr (hu.trans hx.symm),v,
    C.mem_fibre.mpr (hv.trans hx.symm),he⟩
  have h₂ (l) : d.leg j l ∈ C.parts x j.val := C.mem_parts.mpr
    ⟨C.mem_fibre.mpr ((d.restrict j _).trans hx.symm),_,
      C.mem_fibre.mpr ((d.restrict j _).trans hx.symm),d.root_add j l⟩
  have h₃ : C.parts x j.val = {d.leg j false,d.leg j true} := by
    symm
    refine Finset.eq_of_subset_of_card_le (Finset.insert_subset (h₂ _) (Finset.singleton_subset_iff.mpr (h₂ _))) ?_
    obtain ⟨a,b,hn,hp,_,_⟩ := C.parts_eq hb hd
    rw [hp,Finset.card_pair hn,Finset.card_pair (show d.leg j false ≠ d.leg j true from d.distinct hb j true)]
  rw [h₃,Finset.mem_insert,Finset.mem_singleton] at h₁
  obtain ⟨l,hl⟩ : ∃ l, u = d.leg j l := h₁.elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
  refine ⟨l,hl,D.datum.root.injective (add_left_cancel (a := D.datum.root (d.leg j l)) ?_)⟩
  rw [← d.root_add j l,he,hl]

theorem covers {u : D.I} (hu : diagramRestriction C u = r.val) :
    ∃ (k : C.highestLifts r) (l : Bool), u = d.leg k l := by
  obtain ⟨y,hy⟩ := d.multiple
  have he : ∀ z, diagramRestriction C y z = 2 * diagramRestriction C u z := by rw [hu]; exact hy
  have hm : u ∈ C.fibre u := C.mem_fibre.mpr rfl
  rw [← C.parts_cover hb he,Finset.mem_biUnion] at hm
  obtain ⟨k,hk,h⟩ := hm
  obtain ⟨_,v,hv,hs⟩ := C.mem_parts.mp h
  have hk' : k ∈ C.highestLifts r := by rw [highestLifts,ite_eq_left d.multiple,C.doubles_eq hy]; exact hk
  obtain ⟨l,hl,_⟩ := d.legs hb ⟨k,hk'⟩ hu ((C.mem_fibre.mp hv).trans hu) hs
  exact ⟨_,l,hl⟩

theorem permutes (τ : Equiv.Perm D.I) (hτ : ∀ j, diagramRestriction C (τ j) = diagramRestriction C j)
    (hs : ∀ x y z, D.datum.root x = D.datum.root y + D.datum.root z →
      D.datum.root (τ x) = D.datum.root (τ y) + D.datum.root (τ z)) :
    ∃ l : Bool, τ (d.leg j false) = d.leg (C.onHighest r τ hτ j) l ∧
      τ (d.leg j true) = d.leg (C.onHighest r τ hτ j) (!l) :=
  d.legs hb _ ((hτ _).trans (d.restrict j false)) ((hτ _).trans (d.restrict j true)) (hs _ _ _ (d.root j))

private theorem against_highest : D.datum.pairing (d.leg j b) k.val = if j = k then 1 else 0 := by
  change D.datum.toLinearMap (D.datum.root (d.leg j b)) (D.datum.coroot k.val) = _
  rw [d.coroot_add k b,map_add]
  change D.datum.pairing (d.leg j b) (d.leg k b) + D.datum.pairing (d.leg j b) (d.leg k (!b)) = _
  split
  · next e =>
      subst k
      have h := d.adjacent hb j (!b)
      rw [Bool.not_not] at h
      rw [D.datum.pairing_same,h]; decide
  · next e => rw [d.orthogonal hb j k b b e,d.orthogonal hb j k b (!b) e,add_zero]

private theorem highest_against : D.datum.pairing k.val (d.leg j b) = if j = k then 1 else 0 := by
  rw [RootPairing.pairing_eq_add_of_root_eq_add (d.root_add k b)]
  split
  · next e => subst k; rw [D.datum.pairing_same,d.adjacent hb]; decide
  · next e => rw [d.orthogonal hb k j b b (Ne.symm e),d.orthogonal hb k j (!b) b (Ne.symm e),add_zero]

theorem reflect_root : (C.wallReflection hb r).val.weightEquiv (D.datum.root (d.leg j b)) =
    -D.datum.root (d.leg j (!b)) := by
  rw [C.wall_weight,Finset.sum_eq_single_of_mem j.val j.property]
  · have he : D.datum.coroot' j.val (D.datum.root (d.leg j b)) = 1 :=
      (d.against_highest hb j j b).trans (ite_eq_left rfl)
    rw [he,one_smul,d.root_add j b]; abel
  · intro l hl hn
    have e : D.datum.coroot' l (D.datum.root (d.leg j b)) = 0 :=
      (d.against_highest hb j ⟨l,hl⟩ b).trans (ite_eq_right (fun e => hn (congrArg Subtype.val e.symm)))
    rw [e,zero_smul]

theorem reflect_coroot : (C.wallReflection hb r).val.coweightEquiv (D.datum.coroot (d.leg j b)) =
    -D.datum.coroot (d.leg j (!b)) := by
  rw [C.wall_coweight,Finset.sum_eq_single_of_mem j.val j.property]
  · have he : D.datum.root' j.val (D.datum.coroot (d.leg j b)) = 1 :=
      (d.highest_against hb j j b).trans (ite_eq_left rfl)
    rw [he,one_smul,d.coroot_add j b]; abel
  · intro l hl hn
    have e : D.datum.root' l (D.datum.coroot (d.leg j b)) = 0 :=
      (d.highest_against hb j ⟨l,hl⟩ b).trans (ite_eq_right (fun e => hn (congrArg Subtype.val e.symm)))
    rw [e,zero_smul]

end WallPairs
end Langlands.Endoscopy.Weighted.DiagramAmbient
