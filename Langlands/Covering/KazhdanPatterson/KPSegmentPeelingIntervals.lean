import Langlands.Covering.KazhdanPatterson.KPSegmentNestedCommutation
import Langlands.Covering.KazhdanPatterson.KPSegmentSplitProducts
import Langlands.Covering.KazhdanPatterson.KPSegmentIntervalSupport
import Langlands.Covering.KazhdanPatterson.KPSegmentUnlinkedCases
import Langlands.Covering.KazhdanPatterson.KPMultisegmentPrecedenceOrder

/-! # Interval and binomial calculations for peeling linked segments -/

noncomputable section

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  {hn : (n : F) ≠ 0} {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ r, CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ r, LocalSplitData (projection ((K r).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

local notation "𝒢" s:max => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)

set_option hygiene false in
local notation "𝓡" s:max => KPGenuineSmoothRep.{u, u} (𝒢 s) (D s).topology ε

set_option hygiene false in
local notation "Seg" => KPCuspidalSegment.{u, u} hn hA K H c D ε

namespace KPCuspidalSegment

omit [NeZero n] in
/-- The number of common members of two cuspidal segments with their actual support. -/
def overlapLength (A B : Seg) : ℕ :=
  (A.val.support ∩ B.val.support).ncard

/-- Two ordered intervals on a common line are in precedence order when the
second starts later, ends later, and starts by the successor of the first end. -/
theorem interval_precedes_interval (E : Seg) {x y : ℤ} {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hxy : x < y)
    (hends : x + (a : ℤ) < y + (b : ℤ)) (htouch : y ≤ x + (a : ℤ)) :
    (E.interval x a ha).Precedes (E.interval y b hb) := by
  let A := E.interval x a ha
  let B := E.interval y b hb
  have hlink : A.IsLinked B :=
    B.isLinked_interval x a ha htouch (by change x ≤ y + (b : ℤ); omega)
      (by change ¬ (x ≤ y ∧ y + (b : ℤ) ≤ x + (a : ℤ)); omega)
      (by change ¬ (y ≤ x ∧ x + (a : ℤ) ≤ y + (b : ℤ)); omega)
  exact ⟨hlink, A, y, b, hb, rfl, rfl, hxy, hends, htouch⟩

/-- A gap of at least one unused position between two intervals separates them. -/
theorem interval_areSeparated_interval (E : Seg) {x y : ℤ} {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hgap : x + (a : ℤ) < y) :
    (E.interval x a ha).AreSeparated (E.interval y b hb) := by
  constructor
  · intro s t hs₀ hs₁ ht₀ ht₁ he
    have hst := E.weakClassAt_injective he
    change s ≤ x + (a : ℤ) at hs₁
    change y ≤ t at ht₀
    omega
  · intro s t hs₀ hs₁ ht₀ ht₁ he
    have hst := E.weakClassAt_injective he
    change y - 1 ≤ s at hs₀
    change t < x + (a : ℤ) at ht₁
    omega

/-- The missing weak class needed when the start of the later interval is at
least two steps after the start of the earlier interval. -/
theorem interval_memberWeakClass_ne_terminal_first (E : Seg) {x y : ℤ} {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (ha' : 1 < a) (hxy : x + 1 < y) (i : ℕ) :
    (E.interval y b hb).memberWeakClass i ≠
      ((E.interval x a ha).terminal 1 ha').memberWeakClass 0 := by
  rw [memberWeakClass_eq_weakClassAt, memberWeakClass_eq_weakClassAt]
  intro he
  have h := E.weakClassAt_injective he
  change y + (i : ℤ) = x + 1 + (0 : ℤ) at h
  omega

/-- For ordered intervals on one line the actual overlap is measured from the
beginning of the second interval to the end of the first. -/
theorem overlapLength_intervals (E : Seg) {x y : ℤ} {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hxy : x ≤ y) (hends : x + (a : ℤ) ≤ y + (b : ℤ)) :
    (E.interval x a ha).overlapLength (E.interval y b hb) = (x + (a : ℤ) - y).toNat := by
  let j := (x + (a : ℤ) - y).toNat
  have hI := E.interval_support_inter ha hb hxy hends
  by_cases hj : 0 < j
  · have hend : y + (j : ℤ) = x + (a : ℤ) := by dsimp only [j] at hj ⊢; omega
    have hJ : (E.interval y j hj).val.support =
        (E.interval x a ha).val.support ∩ (E.interval y b hb).val.support := by
      rw [E.interval_support_eq_image_Ico, hend, hI]
    rw [overlapLength, ← hJ, support_ncard]
    rfl
  · have hy : ¬ y < x + (a : ℤ) := by dsimp only [j] at hj; omega
    rw [overlapLength, hI, Set.Ico_eq_empty hy, Set.image_empty, Set.ncard_empty]
    omega

omit [NeZero n] in
theorem overlapLength_eq_zero_iff {A B : Seg} :
    A.overlapLength B = 0 ↔ A.val.support ∩ B.val.support = ∅ :=
  Set.ncard_eq_zero (A.val.support_finite.inter_of_left _)

set_option maxHeartbeats 800000 in
theorem Precedes.overlapLength_lt {A B : Seg} (h : A.Precedes B) :
    A.overlapLength B < A.val.length ∧ A.overlapLength B < B.val.length := by
  obtain ⟨_, E, y, b, hb, hAeq, hBeq, hxy, hends, htouch⟩ := h
  have haEq : E.val.length = A.val.length := by
    simpa only [support_ncard] using congrArg Set.ncard hAeq
  have hbEq : b = B.val.length := by
    change (E.interval y b hb).val.length = B.val.length
    rw [← support_ncard (E.interval y b hb), ← support_ncard B, hBeq]
  have hcard : A.overlapLength B = (E.val.start + (E.val.length : ℤ) - y).toNat := by
    rw [overlapLength, ← hAeq, ← hBeq]
    exact E.overlapLength_intervals E.val.length_pos hb hxy.le hends.le
  rw [hcard, ← haEq, ← hbEq]
  omega

end KPCuspidalSegment

set_option maxHeartbeats 1300000 in
/-- First members at different positions on one cuspidal line have different
scalar power values on their singleton socles. -/
theorem KPProductCalculus.exists_scalarPowerValue_ne_of_singleton_intervals
    (hcalc : KPProductCalculus hn hA K H c D ε) (E : Seg) {x y : ℤ} (hxy : x < y)
    {X : 𝓡 (E.interval x 1 Nat.one_pos).val.degree}
    {Y : 𝓡 (E.interval y 1 Nat.one_pos).val.degree}
    {ωX : Subgroup.center (𝒢 (E.interval x 1 Nat.one_pos).val.degree).Extension →* ℂˣ}
    {ωY : Subgroup.center (𝒢 (E.interval y 1 Nat.one_pos).val.degree).Extension →* ℂˣ}
    (hX : IsKPSegmentSocle hn hA K H c D ε (E.interval x 1 Nat.one_pos).val ωX X)
    (hY : IsKPSegmentSocle hn hA K H c D ε (E.interval y 1 Nat.one_pos).val ωY Y) :
    ∃ z : Fˣ, kpScalarPowerValue X z ≠ kpScalarPowerValue Y z := by
  obtain ⟨z, hz⟩ := exists_scalar_abs_lt_one (F := F)
  let A := E.interval x 1 Nat.one_pos
  let B := E.interval y 1 Nat.one_pos
  have hX' := hcalc.kpScalarPowerValue_segmentSocle A.val E.property.1.1 hX z
  have hY' := hcalc.kpScalarPowerValue_segmentSocle B.val E.property.1.1 hY z
  have hnormX : ‖kpScalarPowerValue X z‖ =
      ‖scalarPowerClassValue (fun s => 𝒢 s) D n z (A.memberClass 0)‖ :=
    congrArg norm (hX'.trans (Fin.prod_univ_one fun i : Fin 1 =>
      kpBlockScalar A.val.shape A.val.factors z i))
  have hnormY : ‖kpScalarPowerValue Y z‖ =
      ‖scalarPowerClassValue (fun s => 𝒢 s) D n z (B.memberClass 0)‖ :=
    congrArg norm (hY'.trans (Fin.prod_univ_one fun i : Fin 1 =>
      kpBlockScalar B.val.shape B.val.factors z i))
  have hnorm : ‖kpScalarPowerValue Y z‖ < ‖kpScalarPowerValue X z‖ := by
    rw [hnormX, hnormY, KPCuspidalSegment.norm_memberScalarValue, KPCuspidalSegment.norm_memberScalarValue]
    simp only [Nat.cast_zero, add_zero]
    exact (E.scalarNorm_strictAnti z hz) (show (x : ℝ) < (y : ℝ) by exact_mod_cast hxy)
  exact ⟨z, fun he => hnorm.ne ((congrArg norm he).symm)⟩

private theorem choose_lt_of_lt_of_twice_le {n i k : ℕ} (hik : i < k) (hk : 2 * k ≤ n) :
    n.choose i < n.choose k := by
  induction k with
  | zero => omega
  | succ k ih =>
      have hstep : n.choose k < n.choose (k + 1) := by
        have hmul := Nat.mul_lt_mul_of_pos_left (show k + 1 < n - k by omega)
          (Nat.choose_pos (show k ≤ n by omega))
        have hprod : n.choose (k + 1) * (k + 1) = n.choose k * (n - k) :=
          Nat.choose_succ_right_eq n k
        exact Nat.lt_of_mul_lt_mul_right (hmul.trans_eq hprod.symm)
      by_cases hi : i = k
      · simpa only [hi] using hstep
      · exact (ih (by omega) (by omega)).trans hstep

/-- The count for a proper overlap is strictly smaller than the count for the
original pair. -/
theorem choose_overlap_lt_pair {a b j : ℕ} (ha : j < a) (hb : j < b) :
    (a + b).choose j < (a + b).choose a := by
  by_cases h : a ≤ b
  · exact choose_lt_of_lt_of_twice_le ha (by omega)
  · rw [← Nat.choose_symm (show a ≤ a + b by omega), show a + b - a = b by omega]
    exact choose_lt_of_lt_of_twice_le hb (by omega)

/-- Pascal recurrence for the difference between the whole product count and
the overlap count. The first summand accounts for peeling the later segment.
The second accounts for peeling the earlier segment and is zero for `a = j + 1`. -/
theorem choose_sub_choose_peel {a b j : ℕ} (ha : j < a) (hb : j < b) :
    (a + b).choose a - (a + b).choose j =
      ((a + b - 1).choose a - (if j = 0 then 0 else (a + b - 1).choose (j - 1))) +
        ((a + b - 1).choose (a - 1) - (a + b - 1).choose j) := by
  let m := a + b - 1
  have hm : a + b = m + 1 := by dsimp only [m]; omega
  have hP : (a + b).choose a = m.choose (a - 1) + m.choose a := by
    calc
      (a + b).choose a = (m + 1).choose ((a - 1) + 1) :=
        congrArg₂ Nat.choose hm (by omega)
      _ = m.choose (a - 1) + m.choose a := by
        rw [Nat.choose_succ_succ, show Nat.succ (a - 1) = a by omega]
  have hW : (a + b).choose j = (if j = 0 then 0 else m.choose (j - 1)) + m.choose j := by
    by_cases hj : j = 0
    · simp [hj]
    · rw [ite_eq_right hj]
      calc
        (a + b).choose j = (m + 1).choose ((j - 1) + 1) :=
          congrArg₂ Nat.choose hm (by omega)
        _ = m.choose (j - 1) + m.choose j := by
          rw [Nat.choose_succ_succ, show Nat.succ (j - 1) = j by omega]
  have hLater : (if j = 0 then 0 else m.choose (j - 1)) ≤ m.choose a := by
    by_cases hj : j = 0
    · simp [hj]
    · rw [ite_eq_right hj, show m = a + (b - 1) by dsimp only [m]; omega]
      exact (choose_overlap_lt_pair (show j - 1 < a by omega) (show j - 1 < b - 1 by omega)).le
  have hEarlier : m.choose j ≤ m.choose (a - 1) := by
    by_cases hj : j = a - 1
    · rw [hj]
    · rw [show m = (a - 1) + b by dsimp only [m]; omega]
      exact (choose_overlap_lt_pair (show j < a - 1 by omega) hb).le
  change (a + b).choose a - (a + b).choose j =
    (m.choose a - (if j = 0 then 0 else m.choose (j - 1))) + (m.choose (a - 1) - m.choose j)
  rw [hP, hW]
  omega

end Langlands.KazhdanPatterson
