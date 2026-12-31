import Langlands.Stabilization.Descent.DescentStrict

/-! # Proof of the component comparison and strict induction -/

noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise

namespace Langlands.Stabilization.Descent

open Global StableParameters GeometricCoefficients Endoscopy.Nonstandard
open Nonstandard Nonstandard.Bound DescentRank

namespace DescentStrict

variable {F : Type} [Field F] {B : Pinned F} {i : Vertex B}

private theorem absoluteDegree (i : Vertex B) : degree i = (fixer i).index := by
  let _ := rootAction B
  let S := (fun j : Vertex B => j.val) '' component i
  let f : Gal F → B.datum.I → B.datum.I := fun σ a => (B.pin.galoisAction σ).indexEquiv a
  have horbit : MulAction.orbit (Gal F) S =
      Set.range fun σ : Gal F => (fun j : Vertex B => f σ j.val) '' component i := by
    unfold MulAction.orbit
    apply congrArg Set.range
    funext σ
    change f σ '' ((fun j : Vertex B => j.val) '' component i) = _
    rw [Set.image_image]
  change degree i = (MulAction.stabilizer (Gal F) S).index
  rw [MulAction.index_stabilizer, horbit, ← Nat.card_coe_set_eq]
  rfl

/-- The component degree factors through the stabilizer of the selected twist cycle.
The second factor counts the copies within a simple host. -/
theorem Reduction.degree_eq_index_mul_copies (R : Reduction i) :
    degree i = (MulAction.stabilizer (Gal F) R.cycle).index * R.copies := by
  rw [absoluteDegree, mul_comm]
  exact (Subgroup.relIndex_mul_index R.respects).symm

private theorem degreePos (i : Vertex B) : 0 < degree i := by
  unfold degree
  exact Nat.card_pos

private theorem cycleSum (R : Reduction i) :
    (MulAction.stabilizer (Gal F) R.cycle).index * R.mass R.cycle ≤ R.total ∧
    ((MulAction.stabilizer (Gal F) R.cycle).index * R.mass R.cycle = R.total ↔
      ∀ a, a ∈ MulAction.orbit (Gal F) R.cycle) := by
  let O := MulAction.orbit (Gal F) R.cycle
  let hf : O.Finite := Set.toFinite O
  let s := hf.toFinset
  have mem (a : R.Ω) : a ∈ s ↔ a ∈ O := hf.mem_toFinset
  have eq : (MulAction.stabilizer (Gal F) R.cycle).index * R.mass R.cycle =
      ∑ a ∈ s, R.mass a := by
    rw [MulAction.index_stabilizer, Set.ncard_eq_toFinset_card O hf]
    symm
    calc
      _ = ∑ _a ∈ s, R.mass R.cycle := by
        apply Finset.sum_congr rfl
        intro a ha
        obtain ⟨σ, rfl⟩ := (mem a).mp ha
        exact R.invariant σ R.cycle
      _ = _ := by rw [Finset.sum_const, smul_eq_mul]
  rw [eq]
  refine ⟨Finset.sum_le_sum_of_subset (Finset.subset_univ _), ?_, ?_⟩
  · intro h a
    by_contra hn
    exact (Finset.sum_lt_sum_of_subset (Finset.subset_univ s) (Finset.mem_univ a)
      (mt (mem a).mp hn) (R.positive a) (fun j _ _ => Nat.zero_le (R.mass j))).ne h
  · intro h
    have hs : s = Finset.univ := Finset.eq_univ_of_forall fun a => (mem a).mpr (h a)
    rw [hs]
    rfl

private theorem compareCycle (hr : DescentRankStatement) (R : Reduction i)
    {k : Kind} {n : ℕ} (hf : Fits k R.host R.copies) (hn : R.total ≤ n) :
    degree i * k.cost ≤ n ∧ (degree i * k.cost = n ↔ R.Saturated k n) := by
  let b := (MulAction.stabilizer (Gal F) R.cycle).index
  have deg : degree i = b * R.copies := R.degree_eq_index_mul_copies
  -- The component orbit is finite and nonempty, so both indices are positive.
  have hp := degreePos i
  rw [deg] at hp
  have hb : 0 < b := pos_of_mul_pos_left hp (Nat.zero_le _)
  have hd : 0 < R.copies := pos_of_mul_pos_right hp (Nat.zero_le _)
  obtain ⟨hc, he⟩ := hr hd hf
  have hm : R.host.dim ≤ R.mass R.cycle := by
    rw [R.weight]
    exact Nat.le_mul_of_pos_left _ R.period_pos
  obtain ⟨ho, ha⟩ := cycleSum R
  have hdg : degree i * k.cost = b * (R.copies * k.cost) := by rw [deg, Nat.mul_assoc]
  rw [hdg]
  have hu : b * (R.copies * k.cost) ≤ b * R.mass R.cycle :=
    Nat.mul_le_mul_left b (hc.trans hm)
  refine ⟨hu.trans (ho.trans hn), ?_, ?_⟩
  · intro h
    have htotal := hn.antisymm (h ▸ hu.trans ho : n ≤ R.total)
    have horb := ha.mp (ho.antisymm (hn.trans (h.ge.trans hu)))
    have hdimeq := Nat.eq_of_mul_eq_mul_left hb (hu.antisymm ((ho.trans hn).trans h.ge))
    obtain ⟨hd1, hfull⟩ := he.mp (hc.antisymm (hm.trans hdimeq.ge))
    have hm' := hm.antisymm (hdimeq.ge.trans hc)
    have hpos : 0 < R.host.dim := hm'.symm ▸ R.positive R.cycle
    have hperiod : R.period = 1 := by
      apply Nat.eq_of_mul_eq_mul_right hpos
      rw [one_mul, ← R.weight, hm']
    exact ⟨htotal, horb, hperiod, R.respects.antisymm (Subgroup.relIndex_eq_one.mp hd1), hfull⟩
  · rintro ⟨htotal, horb, hperiod, hfix, hfull⟩
    have hd1 : R.copies = 1 := Subgroup.relIndex_eq_one.mpr hfix.ge
    have hm' : R.mass R.cycle = R.host.dim := by rw [R.weight, hperiod, one_mul]
    rw [he.mpr ⟨hd1, hfull⟩, ← hm']
    exact (ha.mpr horb).trans htotal

private theorem sizes {k : Kind} {H : Shape} {d : ℕ} (h : Fits k H d) (hd : 0 < d) :
    match H with
    | .oddA m => 2 ≤ m
    | .orthogonal m => 4 ≤ m
    | _ => True := by
  induction h with
  | oddB hr hroom => exact hr.trans ((Nat.le_mul_of_pos_left _ hd).trans hroom)
  | oddC hr hroom =>
    exact (le_trans (by decide : 2 ≤ 3) hr).trans ((Nat.le_mul_of_pos_left _ hd).trans hroom)
  | orthogonalB _ hsize _ => exact hsize
  | @rankTwo H _ _ ih => cases H <;> exact ih hd
  | _ => trivial

private theorem particular [NumberField F] {X : Triplet F} {k : Kind} {H : Shape}
    (hf : Fits k H 1) (hfull : Full k H) (h : Folding X H) : X.Particular := by
  obtain ⟨ha, E, f, alg, fin, D, af, ax, lt, sc, p, θ, e, a, hd, ht⟩ := h
  refine ⟨ha, E, f, alg, fin, D, af, ax, lt, sc, p, θ, e, a, ?_, ht⟩
  have hs := sizes hf (by decide)
  cases H with
  | evenA m => cases k <;> simp [Full] at hfull
  | oddA m => exact .inl ⟨hd.2, .inr (.inl ⟨m, hs, hd.1⟩)⟩
  | orthogonal m =>
    have hm : 4 ≤ m := hs
    refine .inl ⟨hd.2, .inl ⟨m - 1, by omega, ?_⟩⟩
    rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]
    exact hd.1
  | exceptional => exact .inl ⟨hd.2, .inr (.inr hd.1)⟩
  | triality => exact .inr ⟨hd.2, hd.1⟩

private theorem central {C : Coordinates F} (p : Pair C) (hc : FullCentre C)
    (hm : Marked p) : p.classOf ∈ centralClasses C := by
  obtain ⟨e, z, t, ht⟩ := hm
  have he : p.mu = C.present 1 (z • e) := by
    rw [ht]
    exact ((C.fibres _ _ _ _).mpr ⟨z, t, by rw [one_mul], by simp⟩).symm
  refine ⟨p, rfl, ⟨_, he⟩, ?_⟩
  intro σ
  -- The same Weyl element sends both the Galois translate and the point to p.mu.
  apply (C.act (p.omega σ)).injective
  rw [p.fixes, he, hc.2.1]

end DescentStrict

open DescentStrict

theorem descentStrict : DescentStrictStatement := by
  intro hr hb
  constructor
  · intro F _ B i R k n hf hn
    exact compareCycle hr R hf hn
  intro F _ _ V A P p G B T h
  have point (i : Vertex B) :
      degree i * cost (scales T i) ≤ A.X.dimSC ∧
      (0 < A.X.dimSC → degree i * cost (scales T i) = A.X.dimSC →
        p.classOf ∈ P.exceptional) := by
    obtain ⟨k, hk, hred⟩ := h.2 i
    rw [hb.1 _ k hk]
    rcases hred with hz | ⟨R, hf, hn, hgeo⟩
    · simp [hz]
      intros
      omega
    obtain ⟨hle, he⟩ := compareCycle hr R hf hn
    refine ⟨hle, fun _ hEq => ?_⟩
    have hs := he.mp hEq
    obtain ⟨hm, hmark⟩ := hgeo hs
    have hone : R.copies = 1 := Subgroup.relIndex_eq_one.mpr hs.2.2.2.1.ge
    rw [hone] at hf
    have hX := particular hf hs.2.2.2.2 hm
    exact ⟨hX, central p (h.1 hX) hmark⟩
  refine ⟨Finset.sup_le fun i _ => (point i).1, ?_⟩
  intro hpos hx
  apply (Finset.sup_lt_iff (show (⊥ : ℕ) < A.X.dimSC from hpos)).mpr
  intro i _
  exact (point i).1.lt_of_ne (fun he => hx ((point i).2 hpos he))

end Langlands.Stabilization.Descent
