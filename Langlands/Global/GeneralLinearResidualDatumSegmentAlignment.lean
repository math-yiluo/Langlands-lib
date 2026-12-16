import Langlands.Global.GeneralLinearResidualDatumRealAlignment
import Langlands.Global.GeneralLinearResidualDatumJoinedCentres

/-! # Alignment along a segment moving one singleton -/
noncomputable section
open Set
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Langlands.Global.GeneralLinearResidual.HeightIntervalChart
variable {b : ℕ} {α : Type*} (D : HeightIntervalChart b)

/-- The real base at abscissa `a` on the line of the strip. -/
def segmentCentre (x : D.Centre) (u : IntervalCentreEuclideanSpace D.m D.d) (a : ℝ) : D.Centre :=
  x + a • (intervalCentreEuclideanEquiv D.m D.d D.hm).symm u

/-- Prospective joins with a later interval of the same label. -/
def joinTargets (L : Fin D.k → α) (j : Fin D.k) : Finset (Fin D.k) := by
  classical
  exact Finset.univ.filter fun h => j < h ∧ L j = L h

/-- Geometric data of a segment raising a singleton out of the cluster. -/
structure IsSingletonSegment (x : D.Centre) (u : IntervalCentreEuclideanSpace D.m D.d)
    (j : Fin D.k) (c r : ℝ) : Prop where
  hu : ‖u‖ = 1
  hc : 0 < c
  hr : 0 < r
  hj : D.m j = 1
  hdir : ∀ h, h ≠ j → intervalCentreDifference D.hm j h u = c
  hsep : D.SeparatedModHalf x univ
  hbases : ∃ R η : ℝ, (∀ i, (D.m i : ℝ) ≤ R) ∧ η ≤ 1 / 2 ∧
    D.IsAdmissibleCentre x j.val R η ∧
    D.IsAdmissibleCentre (D.segmentCentre x u r) (j.val + 1) R η

variable {D} {x : D.Centre} {u : IntervalCentreEuclideanSpace D.m D.d}
    {j h : Fin D.k} {a c r : ℝ} {L : Fin D.k → α}

@[simp] theorem mem_joinTargets : h ∈ D.joinTargets L j ↔ j < h ∧ L j = L h := by
  simp [joinTargets]

theorem segmentCentre_sub (x : D.Centre) (u : IntervalCentreEuclideanSpace D.m D.d)
    (a : ℝ) (i h : Fin D.k) :
    (D.segmentCentre x u a).val i - (D.segmentCentre x u a).val h =
      x.val i - x.val h + a * intervalCentreDifference D.hm i h u := by
  rw [intervalCentreDifference_apply, mul_sub, ← add_sub_add_comm]
  rfl

theorem segmentCentre_eq_raiseCentre (x : D.Centre) (a : ℝ)
    (hdir : ∀ h, h ≠ j → intervalCentreDifference D.hm j h u = c) :
    D.segmentCentre x u a = D.raiseCentre x j (a * c) := by
  apply D.centre_ext
  intro i h
  rw [segmentCentre_sub, raiseCentre_sub]
  have aux (k : Fin D.k) : a * intervalCentreDifference D.hm j k u =
      a * c - (if k = j then a * c else 0) := by
    by_cases hkj : k = j
    · simp [hkj, intervalCentreDifference_apply]
    · simp [hkj, hdir _ hkj]
  have he : intervalCentreDifference D.hm i h u =
      intervalCentreDifference D.hm j h u - intervalCentreDifference D.hm j i u := by
    simp only [intervalCentreDifference_apply]
    ring
  rw [he, mul_sub, aux, aux]
  ring

theorem exists_singletonSegments (D : HeightIntervalChart b) (R η : ℝ) (hη : 0 < η) :
    ∃ X : ℕ → D.Centre,
      (∀ t, D.IsAdmissibleCentre (X t) t R η ∧ D.SeparatedModHalf (X t) univ) ∧
      ∀ j : Fin D.k, D.m j = 1 → (∃ h, h ≠ j) →
        ∃ (u : IntervalCentreEuclideanSpace D.m D.d) (c r : ℝ),
          D.IsSingletonSegment (X j.val) u j c r ∧ X (j.val + 1) = D.segmentCentre (X j.val) u r := by
  obtain ⟨M, hM⟩ := (Set.finite_range D.m).bddAbove
  obtain ⟨X, hX, hstep⟩ := D.exists_admissibleCentres (max R M) (min η (1 / 2)) (by positivity)
  refine ⟨X, fun t => ⟨⟨fun i h hih hi => (le_max_left _ _).trans_lt ((hX t).1.1 i h hih hi),
    fun i h hi hh => ((hX t).1.2 i h hi hh).trans_le (min_le_left _ _)⟩, (hX t).2⟩, ?_⟩
  intro j hj hne
  obtain ⟨u, c, r, hu, hc, hr, he, hdir, _⟩ := hstep j hne
  refine ⟨u, c, r, ⟨hu, hc, hr, hj, hdir, (hX j.val).2,
    max R M, min η (1 / 2), fun i => ?_, min_le_right _ _, (hX j.val).1, ?_⟩, he⟩
  · exact le_max_of_le_right (by exact_mod_cast hM (Set.mem_range_self i))
  · rw [segmentCentre, ← he]
    exact (hX _).1

namespace IsSingletonSegment
variable (H : D.IsSingletonSegment x u j c r)
include H

theorem interior (hjh : j < h) : D.crossingTime x j c h ∈ Ioo 0 r := by
  obtain ⟨R, η, hR, hη, hx, hy⟩ := H.hbases
  have hx' := (abs_lt.mp (hx.2 j h le_rfl hjh.le)).2
  have hy' := hy.1 j h hjh (by omega)
  rw [segmentCentre_sub, H.hdir h hjh.ne'] at hy'
  have hm : (1 : ℝ) ≤ D.m h := by exact_mod_cast D.hm h
  rw [crossingTime, singletonLinePole_re, mem_Ioo, div_lt_iff₀ H.hc]
  exact ⟨div_pos (by linarith) H.hc, by linarith [hR h]⟩

private theorem first {p : Fin D.k × Fin D.k} (ha : a ∈ Icc 0 r)
    (hp : p ∈ D.realPairs (D.segmentCentre x u a) L)
    (ho : D.alignedPoleOrder (D.floorTop (D.segmentCentre x u a)) p ≠ 0) : p.1 = j := by
  obtain ⟨R, η, hR, hη, hx, hy⟩ := H.hbases
  have hb := realPairs_pole_bounds hp ho
  have hlt := (mem_realPairs.mp hp).1
  rw [segmentCentre_eq_raiseCentre _ _ H.hdir, raiseCentre_sub] at hb
  rcases lt_trichotomy p.1 j with hi | hi | hi
  · have hh := hy.1 _ _ hlt (Nat.lt_succ_of_lt hi)
    rw [segmentCentre_eq_raiseCentre _ _ H.hdir, raiseCentre_sub] at hh
    simp only [ite_eq_right hi.ne] at hb hh
    by_cases he : p.2 = j
    · rw [ite_eq_left he] at hb hh
      linarith [hR p.1, hR p.2, mul_le_mul_of_nonneg_right ha.2 H.hc.le]
    · rw [ite_eq_right he] at hb hh
      linarith [hR p.1, hR p.2]
  · exact hi
  · rw [ite_eq_right hi.ne', ite_eq_right (hi.trans hlt).ne'] at hb
    have hg := (abs_lt.mp (hx.2 _ _ hi.le (hi.trans hlt).le)).2
    linarith

theorem pole_iff (ha : a ∈ Icc 0 r) (p : Fin D.k × Fin D.k) :
    (p ∈ D.realPairs (D.segmentCentre x u a) L ∧
      D.alignedPoleOrder (D.floorTop (D.segmentCentre x u a)) p ≠ 0) ↔
    p.1 = j ∧ p.2 ∈ D.joinTargets L j ∧ D.crossingTime x j c p.2 = a := by
  obtain ⟨i, h⟩ := p
  change (_ ∧ _) ↔ i = j ∧ h ∈ D.joinTargets L j ∧ D.crossingTime x j c h = a
  constructor
  · rintro ⟨hp, ho⟩
    have hij : i = j := H.first ha hp ho
    subst i
    obtain ⟨hlt, heq, _⟩ := mem_realPairs.mp hp
    refine ⟨rfl, mem_joinTargets.mpr ⟨hlt, heq⟩, ?_⟩
    have hg := (realPairs_singleton_pole_iff hp H.hj).mp ho
    rw [segmentCentre_sub, H.hdir h (show j < h from hlt).ne'] at hg
    rw [crossingTime, singletonLinePole_re, div_eq_iff H.hc.ne']
    linarith
  · rintro ⟨rfl, ht, ht'⟩
    obtain ⟨hlt, heq⟩ := mem_joinTargets.mp ht
    rw [crossingTime, singletonLinePole_re, div_eq_iff H.hc.ne'] at ht'
    have hg : (D.segmentCentre x u a).val i - (D.segmentCentre x u a).val h =
        ((D.m h : ℝ) + 1) / 2 := by
      rw [segmentCentre_sub, H.hdir h hlt.ne']
      linarith
    have hp : (i, h) ∈ D.realPairs (D.segmentCentre x u a) L := by
      apply mem_realPairs_of_int hlt heq (n := 1)
      simp only [realTop, H.hj, Nat.cast_one, Int.cast_one]
      linarith
    exact ⟨hp, (realPairs_singleton_pole_iff hp H.hj).mpr hg⟩

theorem zero_of_away (ha : a ∈ Icc 0 r)
    (hfree : ∀ h ∈ D.joinTargets L j, D.crossingTime x j c h ≠ a)
    (p : Fin D.k × Fin D.k) (hp : p ∈ D.realPairs (D.segmentCentre x u a) L) :
    D.alignedPoleOrder (D.floorTop (D.segmentCentre x u a)) p = 0 := by
  by_contra ho
  obtain ⟨_, ht, he⟩ := (H.pole_iff ha p).mp ⟨hp, ho⟩
  exact hfree _ ht he

theorem crossings_eq (ht : h ∈ D.joinTargets L j) (he : D.crossingTime x j c h = a) :
    D.alignedCrossings (D.floorTop (D.segmentCentre x u a)) (D.realPairs (D.segmentCentre x u a) L) =
      {h} := by
  have ha : a ∈ Icc 0 r := he ▸ Ioo_subset_Icc_self (H.interior (mem_joinTargets.mp ht).1)
  ext k
  rw [alignedCrossings, Finset.mem_image, Finset.mem_singleton]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨_, _, hp'⟩ := (H.pole_iff ha p).mp (Finset.mem_filter.mp hp)
    exact H.hsep.injOn_crossingTime j H.hc.ne' (mem_univ _) (mem_univ _) (hp'.trans he.symm)
  · rintro rfl
    exact ⟨(j, k), Finset.mem_filter.mpr ((H.pole_iff ha _).mpr ⟨rfl, ht, he⟩), rfl⟩

/-- Use the alignment at the crossing itself. Any two walls strictly bracketing
its time satisfy the geometric conditions on this local clearing product. -/
def isolatedMove (ht : h ∈ D.joinTargets L j) (he : D.crossingTime x j c h = a)
    {l v : ℝ} (hlv : a ∈ Ioo l v) : D.SingletonMove where
  x := x
  u := u
  hu := H.hu
  l := l
  r := v
  hlr := (hlv.1.trans hlv.2).le
  t := D.floorTop (D.segmentCentre x u a)
  P := D.realPairs (D.segmentCentre x u a) L
  hor := fun _ hp => realPairs_oriented hp
  j := j
  hj := H.hj
  hfirst := by
    have ha : a ∈ Icc 0 r := he ▸ Ioo_subset_Icc_self (H.interior (mem_joinTargets.mp ht).1)
    exact fun p hp ho => ((H.pole_iff ha p).mp ⟨hp, ho⟩).1
  c := c
  hpos := H.hc
  hdir := H.hdir
  hsep := by
    rw [H.crossings_eq ht he, Finset.coe_singleton]
    exact injOn_singleton _ _
  hclose := by
    rw [H.crossings_eq ht he]
    simp
  hcross := by
    rw [H.crossings_eq ht he]
    intro i hi
    obtain rfl := Finset.mem_singleton.mp hi
    change D.crossingTime x j c i ∈ Ioo l v
    rw [he]
    exact hlv

end IsSingletonSegment

/-- The real alignment on the entire return segment of a join has zero
residual orders, even at intermediate bases with coincidences. -/
theorem IsAdmissibleCentre.no_pole_half_step {t : ℕ} {R η : ℝ}
    (hx : D.IsAdmissibleCentre x t R η) (hR : ∀ i, (D.m i : ℝ) + 1 / 2 ≤ R)
    (hη : η ≤ 1 / 2) (i : Fin D.k) (ha : a ∈ Icc (0 : ℝ) (1 / 2))
    (p : Fin D.k × Fin D.k) (hp : p ∈ D.realPairs (D.raiseCentre x i a) L) :
    D.alignedPoleOrder (D.floorTop (D.raiseCentre x i a)) p = 0 :=
  (hx.raiseCentre i ha).no_pole (fun k => by linarith [hR k]) (by linarith) hp

end Langlands.Global.GeneralLinearResidual.HeightIntervalChart
