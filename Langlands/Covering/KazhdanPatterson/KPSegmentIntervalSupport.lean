import Langlands.Covering.KazhdanPatterson.KPSegmentDegree
import Mathlib.Order.Interval.Set.Basic

/-! # Integral coordinates on the line of a genuine cuspidal segment -/

noncomputable section

namespace Langlands.KazhdanPatterson.KPCuspidalSegment

open NormalizedTwoCocycle.Extension (inl projection projection_inl)

attribute [local instance] trivialCoefficientAction

universe uF uV

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  {hn : (n : F) ≠ 0} {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ r : ℕ, CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ r, LocalSplitData (projection ((K r).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

variable (Δ : KPCuspidalSegment.{uF, uV} hn hA K H c D ε)

/-- The rank-tagged class of the twist at integer coordinate `j` on the cuspidal line
of the segment. -/
def lineClass (j : ℤ) :
    Σ r : ℕ, letI := (D r).topology;
      SmoothRep.IsoClass.{0, uF, uV} ℂ ((K r).pointwiseMul (determinantTwist H c)).Extension :=
  let σ := (K Δ.val.rank).pointwiseMul (determinantTwist H c)
  let D₀ := D Δ.val.rank
  letI := D₀.topology
  ⟨Δ.val.rank, ((kpRealPowerTwist (inl σ) (projection σ) D₀.continuous_projection
      (projection_inl σ) ε (Δ.val.exponent * j)).obj Δ.val.base).obj.isoClass⟩

set_option maxHeartbeats 600000 in
private theorem supportEquiv_val_interval (a : ℤ) (k : ℕ) (hk : 0 < k) (i : Fin k) :
    ((Δ.interval a k hk).supportEquiv i).val = Δ.lineClass (a + (i.val : ℤ)) := by
  show (letI := (D (Δ.interval a k hk).val.rank).topology
    (⟨(Δ.interval a k hk).val.rank, ((Δ.interval a k hk).val.member i.val).obj.isoClass⟩ :
      Σ r : ℕ, letI := (D r).topology;
        SmoothRep.IsoClass.{0, uF, uV} ℂ ((K r).pointwiseMul (determinantTwist H c)).Extension)) = _
  simp only [lineClass, KPSegment.member, interval, Int.cast_add, Int.cast_natCast]
  rfl

set_option maxHeartbeats 600000 in
/-- All integral coordinates on a cuspidal line give distinct classes. -/
theorem lineClass_injective : Function.Injective Δ.lineClass := by
  intro i j h
  let a := min i j
  let k := (max i j - a).toNat + 1
  have hk : 0 < k := Nat.succ_pos _
  have hai : a ≤ i := min_le_left _ _
  have haj : a ≤ j := min_le_right _ _
  have hib : i ≤ max i j := le_max_left _ _
  have hjb : j ≤ max i j := le_max_right _ _
  let p : Fin k := ⟨(i - a).toNat, by dsimp only [k]; omega⟩
  let q : Fin k := ⟨(j - a).toNat, by dsimp only [k]; omega⟩
  have hp : a + (p.val : ℤ) = i := by dsimp only [p]; omega
  have hq : a + (q.val : ℤ) = j := by dsimp only [q]; omega
  have hs : (Δ.interval a k hk).supportEquiv p = (Δ.interval a k hk).supportEquiv q := by
    apply Subtype.ext
    refine (supportEquiv_val_interval Δ a k hk p).trans ?_
    refine Eq.trans ?_ (supportEquiv_val_interval Δ a k hk q).symm
    rw [hp, hq]
    exact h
  have hcoord := congrArg (fun t : Fin k => a + (t.val : ℤ))
    ((Δ.interval a k hk).supportEquiv.injective hs)
  exact hp.symm.trans (hcoord.trans hq)

set_option maxHeartbeats 600000 in
/-- An interval presentation has the support of the corresponding half-open integer interval. -/
theorem interval_support_eq_image_Ico (a : ℤ) (k : ℕ) (hk : 0 < k) :
    (Δ.interval a k hk).val.support = Δ.lineClass '' Set.Ico a (a + (k : ℤ)) := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, rfl⟩ := hx
    have hlt : i.val < k := i.isLt
    refine ⟨a + (i.val : ℤ), ⟨by omega, by omega⟩, ?_⟩
    exact (supportEquiv_val_interval Δ a k hk i).symm
  · rintro ⟨m, hm, rfl⟩
    obtain ⟨hlo, hhi⟩ := hm
    let i : Fin k := ⟨(m - a).toNat, by omega⟩
    have hi : a + (i.val : ℤ) = m := by dsimp only [i]; omega
    rw [← hi, ← supportEquiv_val_interval Δ a k hk i]
    exact ((Δ.interval a k hk).supportEquiv i).property

set_option maxHeartbeats 600000 in
/-- In precedence order, the union of two intervals on a common line is the interval
from the first beginning to the second end. -/
theorem interval_support_union {a b : ℤ} {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (hstart : a ≤ b) (hend : a + (k : ℤ) ≤ b + (l : ℤ)) (hgap : b ≤ a + (k : ℤ)) :
    (Δ.interval a (b + (l : ℤ) - a).toNat (by omega)).val.support =
      (Δ.interval a k hk).val.support ∪ (Δ.interval b l hl).val.support := by
  have hbound : a + ((b + (l : ℤ) - a).toNat : ℤ) = b + (l : ℤ) := by omega
  have hu : Set.Ico a (a + (k : ℤ)) ∪ Set.Ico b (b + (l : ℤ)) = Set.Ico a (b + (l : ℤ)) := by
    ext x
    simp only [Set.mem_union, Set.mem_Ico]
    omega
  rw [interval_support_eq_image_Ico, hbound, interval_support_eq_image_Ico Δ a k hk,
    interval_support_eq_image_Ico Δ b l hl, ← Set.image_union, hu]

set_option maxHeartbeats 600000 in
/-- The intersection of two ordered intervals on a common line runs from the second beginning
to the first end. It is empty when those endpoints coincide. -/
theorem interval_support_inter {a b : ℤ} {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (hstart : a ≤ b) (hend : a + (k : ℤ) ≤ b + (l : ℤ)) :
    (Δ.interval a k hk).val.support ∩ (Δ.interval b l hl).val.support =
      Δ.lineClass '' Set.Ico b (a + (k : ℤ)) := by
  rw [interval_support_eq_image_Ico Δ a k hk, interval_support_eq_image_Ico Δ b l hl,
    ← Set.image_inter Δ.lineClass_injective, Set.Ico_inter_Ico, max_eq_right hstart, min_eq_left hend]

end Langlands.KazhdanPatterson.KPCuspidalSegment
