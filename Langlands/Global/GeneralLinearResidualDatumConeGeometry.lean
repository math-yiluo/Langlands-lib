import Langlands.Global.GeneralLinearResidualDatumConeShift
import Langlands.Global.GeneralLinearResidualDatumInversionExpansion

/-! # Which inversion residues can be centred directly -/
noncomputable section
open Langlands.GeneralLinear Set NumberField
open Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Langlands.Global.GeneralLinearResidual
variable {b : ℕ} {α : Type*} {L : Fin b → α} {w : Equiv.Perm (Fin b)} {j h : Fin b}

/-- The inversions are compatible with the two centred offsets and the
other equal-label inversions have their gaps on the small side at the crossing. -/
def AllowsPairShift (L : Fin b → α) (w : Equiv.Perm (Fin b)) (j h : Fin b) : Prop :=
  (∀ p ∈ permutationInversions b w, p.2 ≠ j ∧ p.1 ≠ h) ∧
    ∀ p ∈ dominantInversions L w, j ≤ p.1 ∧ (p.1 = j → p.2 ≤ h)

/-- The moving pair has offsets one half and minus one half on the centred plane. -/
def doubleOffsets (j h : Fin b) (a : Fin b) : ℝ :=
  if a = j then 1 / 2 else if a = h then -(1 / 2) else 0

theorem AllowsPairShift.centred (H : AllowsPairShift L w j h) :
    InInversionResidueRegion L w j h (doubleOffsets j h) := by
  constructor
  · rintro ⟨a,l⟩ hp
    obtain ⟨hl, ha⟩ := H.1 _ hp
    change l ≠ j at hl
    change a ≠ h at ha
    change doubleOffsets j h l ≤ doubleOffsets j h a
    simp only [doubleOffsets, ite_eq_right hl, ite_eq_right ha]
    split_ifs <;> norm_num
  · rintro ⟨a,l⟩ hp
    have hn := (Finset.mem_erase.mp hp).1
    change doubleOffsets j h a - doubleOffsets j h l < 1
    unfold doubleOffsets
    split_ifs <;> norm_num
    exact hn (Prod.ext (by assumption) (by assumption))

theorem AllowsPairShift.crossing (H : AllowsPairShift L w j h) {z : Fin b → ℝ}
    (hz : IsDominantWall L j h z) (ht : ∀ a l, j < a → a < l → z a - z l < 1) :
    InInversionResidueRegion L w j h z := by
  refine ⟨inInversionCone_of_antitone w hz.1.antitone, ?_⟩
  rintro ⟨a,l⟩ hp
  obtain ⟨hn, hi⟩ := Finset.mem_erase.mp hp
  obtain ⟨ha, hl⟩ : j ≤ a ∧ (a = j → l ≤ h) := H.2 _ hi
  rcases ha.eq_or_lt with he|he
  · subst a
    have hlt := lt_of_le_of_ne (hl rfl) (fun heq => hn (by rw [heq]))
    change z j - z l < 1
    linarith [hz.1 hlt, hz.2.2.1]
  · exact ht a l he (mem_dominantPairs.mp (dominantInversions_subset _ _ hi)).1

namespace HeightIntervalChart
variable {B : HeightIntervalChart b} {i : Fin B.k} {y : B.Centre}

/-- On an isolated dominant wall, the labels and the real gaps identify
both slots of the double interval, even when neither is an extreme slot. -/
theorem realSlots_zero_of_wall (hm : B.m i = 2) (hs : ∀ l, l ≠ i → B.m l = 1)
    (hL : ∀ a l, (B.slots a).1 = (B.slots l).1 → L a = L l)
    (hz : IsDominantWall L j h (B.realSlots y)) :
    B.realSlots 0 = doubleOffsets j h := by
  let t : Fin (B.m i) := ⟨0, by omega⟩
  let u : Fin (B.m i) := ⟨1, by omega⟩
  let l := B.slots.symm ⟨i,t⟩
  let k := B.slots.symm ⟨i,u⟩
  have hl : B.slots l = ⟨i,t⟩ := B.slots.apply_symm_apply _
  have hk : B.slots k = ⟨i,u⟩ := B.slots.apply_symm_apply _
  have hlt : (B.slots l).2.val = 0 := congrArg (fun p : Σ a, Fin (B.m a) => p.2.val) hl
  have hku : (B.slots k).2.val = 1 := congrArg (fun p : Σ a, Fin (B.m a) => p.2.val) hk
  have hgap : B.realSlots y l - B.realSlots y k = 1 := by
    simp [realSlots, hlt, hku, hl, hk]
  have hlk : l < k := by
    by_contra! h
    linarith [hz.1.antitone h]
  have hpair : (l,k) ∈ dominantPairs L := mem_dominantPairs.mpr
    ⟨hlk, hL l k (by rw [hl, hk])⟩
  have hpair' := hz.2.2.2 (l,k) hpair hgap
  have hlj : l = j := congrArg Prod.fst hpair'
  have hkh : k = h := congrArg Prod.snd hpair'
  funext a
  unfold doubleOffsets
  split_ifs with ha ha'
  · rw [ha, ← hlj]
    norm_num [realSlots, hlt, hl, realTop, hm]
  · rw [ha', ← hkh]
    norm_num [realSlots, hku, hk, realTop, hm]
  · have hne : (B.slots a).1 ≠ i := by
      intro hi
      obtain ⟨⟨m,n⟩, hmn⟩ := B.slots.symm.surjective a
      change B.slots.symm ⟨m,n⟩ = a at hmn
      rw [← hmn, Equiv.apply_symm_apply] at hi
      change m = i at hi
      subst m
      have hnu : n = t ∨ n = u := by
        have hn := n.isLt
        rcases (show n.val = 0 ∨ n.val = 1 by omega) with hn'|hn'
        · exact .inl (Fin.ext hn')
        · exact .inr (Fin.ext hn')
      rcases hnu with rfl | rfl
      · exact ha (hmn.symm.trans hlj)
      · exact ha' (hmn.symm.trans hkh)
    have hm' := hs _ hne
    have ht : (B.slots a).2.val = 0 := by have := (B.slots a).2.isLt; omega
    norm_num [realSlots, realTop, hm', ht]

end HeightIntervalChart

variable {d : Fin b → ℕ} {hb : 0 < b} {x : DatumCentreSpace d}
    {u : IntervalCentreEuclideanSpace (datumSingletonChart d hb).m (datumSingletonChart d hb).d}
    {c r : ℝ} {B : HeightIntervalChart b} {y : B.Centre}
local notation "D" => datumSingletonChart d hb

/-- The stationary slots to the right of the moving singleton stay in
the same small cluster when the moving singleton meets its wall. -/
theorem tail_gap_of_crossingChart (M : (D).IsSingletonSegment x u j c r) (hjh : j < h)
    {hr : (D).d j = (D).d h} (hB : (D).IsCrossingChart x M.hu hr c B y)
    (a l : Fin b) (ha : j < a) (hal : a < l) : B.realSlots y a - B.realSlots y l < 1 := by
  obtain ⟨e, he⟩ := hB.2
  let z := (D).segmentCentre x u ((D).crossingTime x j c h)
  have hz (p : Fin b) : B.realSlots y p = z.val p := by
    rw [← B.planeParameter_re_realSlots y 0 p, ← he]
    exact ((M.crossingParameter_re_gap hjh (e 0)).1 p).trans (singleton_re hb z 0 p)
  rw [hz, hz]
  unfold z
  erw [HeightIntervalChart.segmentCentre_eq_raiseCentre x ((D).crossingTime x j c h) M.hdir,
    HeightIntervalChart.raiseCentre_sub, ite_eq_right ha.ne', ite_eq_right (ha.trans hal).ne']
  obtain ⟨R, η, _, hη, hx, _⟩ := M.hbases
  have hgap := (abs_lt.mp (hx.2 a l ha.le (ha.trans hal).le)).2
  linarith

end Langlands.Global.GeneralLinearResidual
