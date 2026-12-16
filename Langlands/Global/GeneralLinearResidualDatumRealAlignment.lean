import Langlands.Global.GeneralLinearResidualDatumAdmissibleCentres

/-! # Alignment and pole orders on a real interval plane -/
noncomputable section
open Set
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Langlands.Global.GeneralLinearResidual.HeightIntervalChart
variable {b : ℕ} {α : Type*} (D : HeightIntervalChart b) (x : D.Centre)

/-- Real part of the first slot of an interval. -/
def realTop (i : Fin D.k) : ℝ := x.val i + ((D.m i : ℝ) - 1) / 2

/-- Integral reference heights, translated separately in each congruence class. -/
def floorTop (i : Fin D.k) : ℤ := ⌊D.realTop x i⌋

/-- Ordered pairs with equal labels and congruent top heights modulo the integers. -/
def realPairs (L : Fin D.k → α) : Finset (Fin D.k × Fin D.k) := by
  classical
  exact Finset.univ.filter fun p => p.1 < p.2 ∧ L p.1 = L p.2 ∧
    D.realTop x p.1 - D.realTop x p.2 = (D.floorTop x p.1 : ℝ) - D.floorTop x p.2

variable {D x} {L : Fin D.k → α} {p : Fin D.k × Fin D.k} {i h : Fin D.k}

theorem mem_realPairs : p ∈ D.realPairs x L ↔ p.1 < p.2 ∧ L p.1 = L p.2 ∧
    D.realTop x p.1 - D.realTop x p.2 = (D.floorTop x p.1 : ℝ) - D.floorTop x p.2 := by
  simp [realPairs]

theorem realPairs_oriented (hp : p ∈ D.realPairs x L) : p.swap ∉ D.realPairs x L := by
  intro he
  exact (mem_realPairs.mp hp).1.not_ge (mem_realPairs.mp he).1.le

theorem floorTop_sub_of_int {n : ℤ} (hn : D.realTop x i - D.realTop x h = n) :
    D.floorTop x i - D.floorTop x h = n := by
  have he : D.realTop x i = D.realTop x h + n := by linarith
  rw [floorTop, floorTop, he, Int.floor_add_intCast]
  omega

theorem mem_realPairs_of_int (hih : i < h) (hL : L i = L h) {n : ℤ}
    (hn : D.realTop x i - D.realTop x h = n) : (i, h) ∈ D.realPairs x L := by
  refine mem_realPairs.mpr ⟨hih, hL, ?_⟩
  rw [hn, ← Int.cast_sub, floorTop_sub_of_int hn]

theorem planeParameter_re_top (v : IntervalCentreEuclideanSpace D.m D.d) (a : Fin b) :
    (D.planeParameter x v a).re = D.realTop x (D.slots a).1 - (D.slots a).2.val := by
  simp [planeParameter, intervalArray, intervalExponent, realTop]
  ring

/-- In particular, the powers for equality and difference one are counted on
exactly the corresponding real hyperplanes through this base. -/
theorem mem_alignedPairs_realPairs (v : IntervalCentreEuclideanSpace D.m D.d)
    (n : ℤ) (q : Fin b × Fin b) :
    q ∈ D.alignedPairs (D.floorTop x) (D.realPairs x L) n ↔
      (D.slots q.1).1 < (D.slots q.2).1 ∧ L (D.slots q.1).1 = L (D.slots q.2).1 ∧
        (D.planeParameter x v q.1).re - (D.planeParameter x v q.2).re = n := by
  rw [planeParameter_re_top, planeParameter_re_top, alignedPairs, Finset.mem_biUnion]
  constructor
  · rintro ⟨p, hp, hq⟩
    obtain ⟨rfl, hn⟩ := (D.mem_pairFibre _).mp hq
    obtain ⟨hlt, heq, hd⟩ := mem_realPairs.mp hp
    refine ⟨hlt, heq, ?_⟩
    simp only [referenceHeight] at hn
    dsimp only at hd
    rw [← hn]
    push_cast
    linarith
  · rintro ⟨hlt, heq, hd⟩
    have hn : D.realTop x (D.slots q.1).1 - D.realTop x (D.slots q.2).1 =
        ((n + (D.slots q.1).2.val - (D.slots q.2).2.val : ℤ) : ℝ) := by
      push_cast
      linarith
    refine ⟨_, mem_realPairs_of_int hlt heq hn, (D.mem_pairFibre _).mpr ⟨rfl, ?_⟩⟩
    have := floorTop_sub_of_int hn
    unfold referenceHeight
    omega

/-- A surviving order requires at least unit separation and at most the
half-sum of the lengths. -/
theorem realPairs_pole_bounds (hp : p ∈ D.realPairs x L)
    (ho : D.alignedPoleOrder (D.floorTop x) p ≠ 0) :
    1 ≤ x.val p.1 - x.val p.2 ∧ x.val p.1 - x.val p.2 ≤ ((D.m p.1 : ℝ) + D.m p.2) / 2 := by
  have he := (mem_realPairs.mp hp).2.2
  unfold realTop at he
  rw [alignedPoleOrder_eq] at ho
  split_ifs at ho with h
  · unfold referenceLower at h
    have h₁ : (D.floorTop x p.2 : ℝ) - D.m p.2 + 1 + 1 ≤
        (D.floorTop x p.1 : ℝ) - D.m p.1 + 1 := by
      exact_mod_cast (show D.floorTop x p.2 - D.m p.2 + 1 + 1 ≤
        D.floorTop x p.1 - D.m p.1 + 1 by omega)
    have h₂ : (D.floorTop x p.1 : ℝ) - D.m p.1 + 1 ≤ (D.floorTop x p.2 : ℝ) + 1 := by
      exact_mod_cast h.2.1
    have h₃ : (D.floorTop x p.2 : ℝ) + 1 ≤ (D.floorTop x p.1 : ℝ) := by exact_mod_cast h.2.2
    constructor <;> linarith
  · contradiction

/-- With a moving singleton, the excess is precisely one at a join. -/
theorem realPairs_singleton_pole_iff (hp : (i, h) ∈ D.realPairs x L) (hi : D.m i = 1) :
    D.alignedPoleOrder (D.floorTop x) (i, h) ≠ 0 ↔
      x.val i - x.val h = ((D.m h : ℝ) + 1) / 2 := by
  have he := (mem_realPairs.mp hp).2.2
  simp only [realTop, hi, Nat.cast_one] at he
  have hm := D.hm h
  rw [alignedPoleOrder_eq]
  simp only [referenceLower, hi, Nat.cast_one]
  split_ifs with hl
  · have heq : (D.floorTop x i : ℝ) = (D.floorTop x h : ℝ) + 1 := by
      exact_mod_cast (show D.floorTop x i = D.floorTop x h + 1 by omega)
    exact iff_of_true one_ne_zero (by linarith)
  · refine iff_of_false (not_not.mpr rfl) fun hbad => ?_
    have heq : D.floorTop x i = D.floorTop x h + 1 := by
      exact_mod_cast (show (D.floorTop x i : ℝ) = (D.floorTop x h : ℝ) + 1 by linarith)
    omega

theorem IsAdmissibleCentre.no_pole {t : ℕ} {R η : ℝ} (hx : D.IsAdmissibleCentre x t R η)
    (hR : ∀ a, (D.m a : ℝ) ≤ R) (hη : η ≤ 1) (hp : p ∈ D.realPairs x L) :
    D.alignedPoleOrder (D.floorTop x) p = 0 := by
  by_contra ho
  have hb := realPairs_pole_bounds hp ho
  have hlt := (mem_realPairs.mp hp).1
  by_cases ha : p.1.val < t
  · linarith [hx.1 _ _ hlt ha, hR p.1, hR p.2]
  · have hg := hx.2 p.1 p.2 (by omega) (by omega)
    linarith [(abs_lt.mp hg).2]

end Langlands.Global.GeneralLinearResidual.HeightIntervalChart
