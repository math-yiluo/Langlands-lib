import Langlands.Endoscopy.Weighted.DiagramAdjacentPair

/-! # Partition of a restriction fibre by lifts of the double -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.DiagramAmbient
open Nonstandard Function
open scoped Classical

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} (C : DiagramAmbient P H G)
  (hb : T.θ.indexEquiv '' D.simple = D.simple) [Fintype D.I]

/-- The possible summands above the restriction of `i` in a decomposition
of `b` into two roots having that restriction. -/
def parts (i b : D.I) : Finset D.I :=
  (C.fibre i).filter fun a => ∃ c ∈ C.fibre i, D.datum.root b = D.datum.root a + D.datum.root c

theorem mem_parts {i b a : D.I} : a ∈ C.parts i b ↔ a ∈ C.fibre i ∧
    ∃ c ∈ C.fibre i, D.datum.root b = D.datum.root a + D.datum.root c := Finset.mem_filter

include hb

theorem neighbour_unique {a c d : D.I} (hc : c ∈ C.fibre a) (hd : d ∈ C.fibre a)
    (pc : D.datum.pairing c a = -1) (pd : D.datum.pairing d a = -1) : c = d := by
  by_contra h
  have hca : c ≠ a := by intro e; rw [e, D.datum.pairing_same] at pc; contradiction
  have hda : d ≠ a := by intro e; rw [e, D.datum.pairing_same] at pd; contradiction
  have hp := C.fibre_column_pos hb a
  have ha : a ∈ C.fibre a := C.mem_fibre.mpr rfl
  have hc' := Finset.mem_erase.mpr ⟨hca, hc⟩
  have hd' := Finset.mem_erase.mpr ⟨Ne.symm h, Finset.mem_erase.mpr ⟨hda, hd⟩⟩
  rw [← Finset.add_sum_erase _ _ ha, ← Finset.add_sum_erase _ _ hc',
    ← Finset.add_sum_erase _ _ hd', D.datum.pairing_same,pc,pd] at hp
  have hn : ∑ x ∈ (((C.fibre a).erase a).erase c).erase d, D.datum.pairing x a ≤ 0 := by
    refine Finset.sum_nonpos fun x hx => ?_
    obtain ⟨h₁,h₂⟩ := Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
    exact C.fibre_pairing_nonpos hb (C.mem_fibre.mp h₂) h₁
  omega

theorem parts_disjoint (i j : D.I) : (C.fibre j : Set D.I).PairwiseDisjoint (C.parts i) := by
  intro b _ b' _ hne
  apply Finset.disjoint_left.mpr
  intro a ha ha'
  obtain ⟨ha,c,hc,h⟩ := C.mem_parts.mp ha
  obtain ⟨_,d,hd,h'⟩ := C.mem_parts.mp ha'
  have ec := (C.mem_fibre.mp hc).trans (C.mem_fibre.mp ha).symm
  have ed := (C.mem_fibre.mp hd).trans (C.mem_fibre.mp ha).symm
  have e := C.neighbour_unique hb (C.mem_fibre.mpr ec) (C.mem_fibre.mpr ed)
    (C.pairing_of_fibre_sum hb ec h) (C.pairing_of_fibre_sum hb ed h')
  apply hne
  apply D.datum.root.injective
  rw [h,h',e]

theorem parts_eq {i b : D.I} (he : ∀ y, diagramRestriction C b y = 2 * diagramRestriction C i y) :
    ∃ a c, a ≠ c ∧ C.parts i b = {a,c} ∧
      D.datum.root b = D.datum.root a + D.datum.root c ∧
      D.datum.coroot b = D.datum.coroot a + D.datum.coroot c := by
  obtain ⟨a,c,ha,hc,hp,hr,hs⟩ := C.double_fibre_pair hb he
  have hne : a ≠ c := by intro h; rw [h, D.datum.pairing_same] at hp; contradiction
  refine ⟨a,c,hne,?_,hr,hs⟩
  ext x
  rw [mem_parts, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hx,d,hd,h⟩
    have ex := C.mem_fibre.mp hx
    have hbx : D.datum.pairing b x = 1 := by
      rw [RootPairing.pairing_eq_add_of_root_eq_add h, D.datum.pairing_same,
        C.pairing_of_fibre_sum hb ((C.mem_fibre.mp hd).trans ex.symm) h]
      decide
    by_contra! hn
    have hax := C.fibre_pairing_nonpos hb (ha.trans ex.symm) hn.1.symm
    have hcx := C.fibre_pairing_nonpos hb (hc.trans ex.symm) hn.2.symm
    rw [RootPairing.pairing_eq_add_of_root_eq_add hr] at hbx
    omega
  · rintro (rfl|rfl)
    · exact ⟨C.mem_fibre.mpr ha,c,C.mem_fibre.mpr hc,hr⟩
    · exact ⟨C.mem_fibre.mpr hc,a,C.mem_fibre.mpr ha,hr.trans (add_comm _ _)⟩

theorem parts_cover {i j : D.I} (he : ∀ y, diagramRestriction C j y = 2 * diagramRestriction C i y) :
    (C.fibre j).biUnion (C.parts i) = C.fibre i := by
  ext x
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨b, _, hx⟩
    exact (C.mem_parts.mp hx).1
  intro hx
  obtain ⟨a,c,ha,hc,_,hr,_⟩ := C.double_fibre_pair hb he
  obtain ⟨k,rfl⟩ := ((C.sameCycle_iff hb).mpr (ha.trans (C.mem_fibre.mp hx).symm)).exists_nat_pow_eq
  refine ⟨_, C.mem_fibre.mpr (C.restrict_iterate j k), C.mem_parts.mpr
    ⟨hx,_,C.mem_fibre.mpr ((C.restrict_iterate c k).trans hc),?_⟩⟩
  change D.datum.root (T.θ.indexEquiv^[k] j) = D.datum.root (T.θ.indexEquiv^[k] a) + _
  clear hx
  induction k with
  | zero => exact hr
  | succ k ih =>
    simp only [iterate_succ_apply', ← T.θ.toHom.root_weightMap_apply, ih, map_add]

theorem double_sums {i j : D.I} (he : ∀ y, diagramRestriction C j y = 2 * diagramRestriction C i y) :
    (C.fibre i).card = 2 * (C.fibre j).card ∧
    ∑ a ∈ C.fibre i, D.datum.root a = ∑ b ∈ C.fibre j, D.datum.root b ∧
    ∑ a ∈ C.fibre i, D.datum.coroot a = ∑ b ∈ C.fibre j, D.datum.coroot b := by
  have h (b : D.I) (h : b ∈ C.fibre j) := C.parts_eq hb (i := i) (b := b)
    (fun y => by rw [C.mem_fibre.mp h,he])
  have hd := C.parts_disjoint hb i j
  rw [← C.parts_cover hb he, Finset.card_biUnion hd, Finset.sum_biUnion hd, Finset.sum_biUnion hd]
  refine ⟨?_,?_,?_⟩
  · rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun b hb' => ?_
    obtain ⟨a,c,hn,hp,_,_⟩ := h b hb'
    rw [hp, Finset.card_pair hn]
  · refine Finset.sum_congr rfl fun b hb' => ?_
    obtain ⟨a,c,hn,hp,hr,_⟩ := h b hb'
    rw [hp, Finset.sum_pair hn,hr]
  · refine Finset.sum_congr rfl fun b hb' => ?_
    obtain ⟨a,c,hn,hp,_,hs⟩ := h b hb'
    rw [hp, Finset.sum_pair hn,hs]

theorem card_fibre (i : D.I) : (C.fibre i).card = minimalPeriod T.θ.indexEquiv i := by
  simpa [fibre] using C.fibre_sum hb (fun _ => (1 : ℕ)) i

omit [Fintype D.I] in
theorem double_period {i j : D.I} (he : ∀ y, diagramRestriction C j y = 2 * diagramRestriction C i y) :
    minimalPeriod T.θ.indexEquiv i = 2 * minimalPeriod T.θ.indexEquiv j := by
  let := Fintype.ofFinite D.I
  rw [← C.card_fibre hb, ← C.card_fibre hb]
  exact (C.double_sums hb he).1

end Langlands.Endoscopy.Weighted.DiagramAmbient
