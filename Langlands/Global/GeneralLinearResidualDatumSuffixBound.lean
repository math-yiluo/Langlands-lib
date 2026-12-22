import Langlands.Global.GeneralLinearResidualDatumSuffixResidue
import Langlands.Global.GeneralLinearResidualDatumSigns

/-! # A strict exponent bound from a suffix with at most one matching unit gap -/
noncomputable section
open MeasureTheory NumberField CategoryTheory AlgebraicGeometry Set Filter
open scoped InnerProductSpace ComplexConjugate Classical Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000
namespace Langlands.Global.GeneralLinearResidual
open GroupScheme GroupScheme.GeneralLinear AdelicGroupPoints GeneralLinearGroupPoints
open Langlands.Analysis Langlands.Automorphic Langlands.Unramified RestrictionSplitCentre
open Langlands.Automorphic.DiscreteHeckeIsolation
attribute [local instance] discreteHeckeGeneralLinearIsAffine discreteHeckeGeneralLinearLocallyOfFiniteType
variable {b : ℕ} {α : Type*} {L : Fin b → α} {j h k : Fin b}
local notation "Y" => (Fin b → ℝ)
local notation "Z" => (Fin b → ℂ)
local notation "P" => (Fin b × Fin b)

/-- Matching unit gaps with both indices in the suffix starting at `k`. -/
def suffixUnitPairs (L : Fin b → α) (s : Z) (k : Fin b) : Finset P :=
  (matchedUnitPairs L s).filter fun q => k ≤ q.1

variable {F : Type} [Field F] [NumberField F] {a : ℕ} {d : Fin b → ℕ}
    {hd : ∑ i, (d i + 1) = a + 1} {hb : 0 < b} {X : ℕ → DatumCentreSpace d}
local notation "D₀" => datumSingletonChart d hb

namespace DatumGramContour
variable {C : DatumGramContour F a d hd} {hc : C.HasCorootChart}
    {g G : Fin C.l → (Fin b → ℂ) → ℂ} {f : (Fin b → ℝ) → ℂ}

private theorem suffix_base (H : C.HasDominantBounds g L) (hc : C.HasCorootChart)
    (hX : (D₀).IsOrderedPath X (b + 2) (1 / 2)) (hk : ∃ i, i < k)
    (heq : ∀ i j, d i = d j) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) :
    (D₀).groupedEntry (X k.val) (C.blockSum hc f g) ∈ gramWallBound k 1 := by
  let x := X k.val
  have hanti : Antitone x.val := (hX.2 _).antitone
  have hg (i l : Fin b) (hi : i < k) (hil : i < l) : (b : ℝ) + 2 < x.val i - x.val l :=
    (hX.1.1 k.val).1.1 i l hil hi
  have ht (i l : Fin b) (hi : k ≤ i) (hl : k ≤ l) : x.val i - x.val l < 1 / 2 :=
    (abs_lt.mp ((hX.1.1 k.val).1.2 i l hi hl)).2
  have hwidth (i : Fin b) : x.val k - x.val i ≤ 1 := by
    rcases le_total i k with hi|hi
    · linarith [hanti hi]
    · linarith [ht k i le_rfl hi]
  have hn : x.val k ≤ 0 := by
    obtain ⟨l,hl⟩ := hk
    have hx := LinearMap.mem_ker.mp x.property
    simp only [intervalCentreForm_apply, one_mul, fun i => heq i k, ← Finset.mul_sum] at hx
    have hz := (mul_eq_zero.mp hx).resolve_left (by positivity)
    have hu := Finset.single_le_sum (f := fun i => x.val i - x.val k + 1)
      (fun i _ => by linarith [hwidth i]) (Finset.mem_univ l)
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, hz, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hu
    by_contra! h
    linarith [hg l k hl hl, mul_nonneg (Nat.cast_nonneg (α := ℝ) b) h.le]
  apply groupedEntry_wallBound hc (HeightIntervalChart.datumSingletonChart_matches d hb) hf hs _
    (by rw [one_mul, singleton_realSlots]; exact hn)
    (fun i => by rw [one_mul, singleton_realSlots]; exact hwidth i)
  let W : Set Z := {z | (fun i => (z i).re) = x.val}
  have hw (z : Z) (hz : z ∈ W) : Antitone (fun i => (z i).re) ∧
      (∀ i, |(z i).re| ≤ ‖x.val‖) ∧
      ∀ p ∈ dominantPairs L \ ∅, 1 / 2 ≤ ‖z p.1 - z p.2 - 1‖ := by
    have hr (i) : (z i).re = x.val i := congrFun hz i
    refine ⟨by rwa [show (fun i => (z i).re) = x.val from hz], fun i => ?_, fun q hq => ?_⟩
    · rw [hr]; exact norm_le_pi_norm x.val i
    have hl := (mem_dominantPairs.mp (Finset.mem_sdiff.mp hq).1).1
    apply le_trans _ (Complex.abs_re_le_norm _)
    rw [Complex.sub_re, Complex.one_re, Complex.sub_re, hr, hr]
    rcases lt_or_ge q.1 k with h|h
    · exact le_trans (by linarith [hg _ _ h hl, Nat.cast_nonneg (α := ℝ) b]) (le_abs_self _)
    · exact le_trans (by linarith [ht _ _ h (h.trans hl.le)]) (neg_le_abs _)
  obtain ⟨U, R, A, N, ho, hU, ha, hR, hB⟩ := H.cancel (Finset.empty_subset _) (by norm_num) hw
  have he (i) (z) (hz : z ∈ U) : g i z = R i z := by
    simpa [coordinateDifferenceProduct] using ((hR i).2 z hz (by simp [coordinateDifferenceProduct])).symm
  have hreg : C.HasRegularPlaneSegment (B := D₀) g x x := by
    refine ⟨U, A, N, ho, ha, fun i => (hR i).1.congr (he i), fun z hz => ?_⟩
    have hm : z ∈ W := by simpa only [W, mem_ofPred_eq, singleton_realSlots, segment_same, mem_singleton_iff] using hz
    refine ⟨hU hm, fun i => ?_⟩
    rw [he i z (hU hm)]
    exact hB z hm i
  exact hreg.left

open private crossing_mem_segment from Langlands.Global.GeneralLinearResidualDatumDominantResidue
open private path_step from Langlands.Global.GeneralLinearResidualDatumPathResidues

variable [CompactSpace (AdeleQuotient F)] {S : ∀ i, CuspidalOperatorRealization F (d i)}
    {v : (Fin b → ℝ) → (Fin b → ℝ) → ℂ} {t : Fin b × Fin b → ℝ}

private theorem separated_on_step (hX : (D₀).IsOrderedPath X (b + 2) (1 / 2))
    {l : Fin b} (hl : k ≤ l) {z : DatumCentreSpace d}
    (hz : z ∈ segment ℝ (X l.val) (X (l.val + 1))) : HasSeparatedPrefix k z.val := by
  obtain ⟨p, q, hp, hq, he, rfl⟩ := hz
  intro i m hi him
  have hil : i.val < l.val := hi.trans_le hl
  have hg (n : ℕ) (hn : i.val < n) : 2 ≤ (X n).val i - (X n).val m := by
    have h := (hX.1.1 n).1.1 i m him hn
    change (b : ℝ) + 2 < (X n).val i - (X n).val m at h
    linarith [Nat.cast_nonneg (α := ℝ) b]
  change 2 ≤ p * (X l.val).val i + q * (X (l.val + 1)).val i -
    (p * (X l.val).val m + q * (X (l.val + 1)).val m)
  linarith [mul_le_mul_of_nonneg_left (hg _ hil) hp,
    mul_le_mul_of_nonneg_left (hg _ (Nat.lt_succ_of_lt hil)) hq]

private theorem IsPathJump.suffix_bound
    {l : Fin b} {q : ↥((D₀).joinTargets (sourceLabels S) l)}
    (H : C.IsPathJump hc (filteredBlocks (suffixFilter (sourceLabels S) k j h) t g)
      (D := D₀) (sourceLabels S) X S f (b + 2) (1 / 2) l q v)
    (hg : C.IsDominantNumerator g (sourceLabels S) G)
    (hX : (D₀).IsOrderedPath X (b + 2) (1 / 2))
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f)
    (hk : ∃ i, i < k) (hl : k ≤ l) : v ∈ gramWallBound k 1 := by
  obtain ⟨u, c, r, M, D, y, i, σ, _, he, hD, hJ, hC, _, _, rfl⟩ := H
  let w := D.raiseCentre y i (1 / 2)
  obtain ⟨z, hz, hw⟩ := dominantWall_of_crossingChart hX M q.property he hC
  have hzw : D.realSlots w = z := funext fun a =>
    (D.planeParameter_re_realSlots w 0 a).symm.trans ((hw 0).1 a)
  have hwall : IsDominantWall (sourceLabels S) l q.val (D.realSlots w) := hzw.symm ▸ hz
  rw [(hg.filtered _ t).joinedBlockEntry_eq hz (fun v => (hw v).1) hc hb (fun v => (hw v).2)]
  apply Submodule.smul_mem
  apply Submodule.smul_mem
  by_cases hpair : (l,q.val) = (j,h)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    have hm (a) : D.m a = (if a = i then 1 else 0) + 1 := hJ.2.2.2.1 a
    have h0 := HeightIntervalChart.realSlots_zero_of_wall
      (show D.m i = 2 by rw [hm, ite_eq_left rfl]) (fun a ha => by rw [hm, ite_eq_right ha])
      (fun a m ha => (hD.2 a).symm.trans ((congrArg (sourceLabels S ∘ σ) ha).trans (hD.2 m))) hwall
    refine hg.suffix_wallBound hc (D.matchesRanks_of_labels S hD) hf hs hwall h0 hk hl ?_ t
    have hlt := (HeightIntervalChart.mem_joinTargets.mp q.property).1
    let z' := (D₀).segmentCentre (X l.val) u ((D₀).crossingTime (X l.val) l c q.val)
    have hz' : z' ∈ segment ℝ (X l.val) (X (l.val + 1)) := by
      rw [he]; exact crossing_mem_segment M hlt
    obtain ⟨e, he'⟩ := hC.2
    have hw' : D.realSlots w = z'.val := by
      funext a
      rw [← D.planeParameter_re_realSlots w 0 a, ← he']
      exact ((M.crossingParameter_re_gap hlt (e 0)).1 a).trans (singleton_re hb z' 0 a)
    rw [hw']
    exact separated_on_step hX hl hz'
  · have hmem : (l,q.val) ∈ suffixFilter (sourceLabels S) k j h :=
      Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hpair,hz.2.1⟩,hl⟩
    rw [dominantEntry_filtered_zero hc hmem (fun v => (hw v).2)]
    exact Submodule.zero_mem _

theorem IsDominantNumerator.suffix_path_bound
    (H : C.IsDominantNumerator g (sourceLabels S) G) (hc : C.HasCorootChart)
    (hX : (D₀).IsOrderedPath X (b + 2) (1 / 2)) (hk : ∃ i, i < k)
    (heq : ∀ i j, d i = d j) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f)
    (j h : Fin b) (t : P → ℝ) :
    (D₀).groupedEntry (X (b - 1))
      (C.blockSum hc f (filteredBlocks (suffixFilter (sourceLabels S) k j h) t g)) ∈
        gramWallBound k 1 := by
  let J := suffixFilter (sourceLabels S) k j h
  have hG := hasDominantBounds_iff.mpr ⟨_, H.filtered J t⟩
  suffices ∀ n, k.val ≤ n → n < b → (D₀).groupedEntry (X n)
      (C.blockSum hc f (filteredBlocks J t g)) ∈ gramWallBound k 1 from
    this (b - 1) (by omega) (by omega)
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact fun _ => suffix_base hG hc hX hk heq hf hs
  | succ n hn ih =>
    intro hsuc
    let l : Fin b := ⟨n, by omega⟩
    have ho : ∃ m, m ≠ l := ⟨⟨n+1,hsuc⟩, by simp [l]⟩
    obtain ⟨U, hU, he⟩ := path_step (HeightIntervalChart.singleton_labels S hb) hf hs hX.1 l rfl ho
      (fun _ hz => hG.tube hc hb (hX.strictAnti_segment _ _ hz))
    rw [show n = l.val from rfl, he]
    exact Submodule.add_mem _ (ih (by omega)) (Submodule.sum_mem _ fun q _ =>
      (hU q).suffix_bound H hX hf hs hk hn)

end DatumGramContour
open DatumGramContour
variable [CompactSpace (AdeleQuotient F)] {S : ∀ i, CuspidalOperatorRealization F (d i)}
    {φ : AdelicGL F (a + 1) → ℂ} {s : Fin b → ℂ}

/-- At the start of a proper suffix with at most one matching unit gap,
the real exponent is strictly less than one half. -/
theorem HasDatumPacketEvaluation.strict_suffix_bound
    (H : HasDatumPacketEvaluation d hd S φ s) (k : Fin b) (hk : ∃ i, i < k)
    (hsuf : (suffixUnitPairs (sourceLabels S) s k).card ≤ 1) : (s k).re < 1 / 2 := by
  by_cases hw : HasDatumWallIn (sourceLabels S) s (Ici k)
  case neg =>
    obtain ⟨i,hi⟩ := hk
    exact (H.neg_of_no_suffix_wall k i hi hw).trans (by norm_num)
  obtain ⟨j, hj, h, _, hp⟩ := hw
  have hmem : (j,h) ∈ suffixUnitPairs (sourceLabels S) s k :=
    Finset.mem_filter.mpr ⟨mem_matchedUnitPairs.mpr hp,hj⟩
  have hb : 0 < b := (Nat.zero_le j.val).trans_lt j.isLt
  let J := suffixFilter (sourceLabels S) k j h
  obtain ⟨t, ht⟩ := exists_wallMultiplier_ne_zero (J := J) (s := s) (by
    intro q hq hgap
    obtain ⟨hq',hkq⟩ := Finset.mem_filter.mp hq
    obtain ⟨hne,hdq⟩ := Finset.mem_erase.mp hq'
    have hm : q ∈ matchedUnitPairs (sourceLabels S) s := Finset.mem_filter.mpr ⟨hdq,hgap⟩
    exact hne (Finset.card_le_one.mp hsuf q (Finset.mem_filter.mpr ⟨hm,hkq⟩) _ hmem))
  have heq := H.equalRanks
  obtain ⟨hS, hφ, f, hf, hs, w, hw⟩ := H
  obtain ⟨C, hc, c, _, he⟩ := exists_initialPairing F a d hd hS hφ
  obtain ⟨g, R, hg⟩ := (cuspidalPairGrowth F).inversion hb hS hφ C hc
  obtain ⟨X, m, hX, _, hu, hinit⟩ := hg.initialPath hS hφ (b + 2) (1 / 2) (by norm_num)
  obtain ⟨hint, hav⟩ := hinit f hf hs
  let D := datumSingletonChart d hb
  have hG := hasDominantBounds_iff.mpr ⟨_, hg.1.complete⟩
  let V := projectedDatumPacket F a d hd hS hφ hf hs
  have hpair : (fun u v => ⟪V u, V v⟫_ℂ) = ((c : ℂ) * (m : ℂ)) •
      D.groupedEntry (X (b - 1)) (C.blockSum hc f g) := by
    rw [mul_smul, ← hav, ← C.initialPairing_eq_averagedPairing hc hint]
    exact funext fun u => funext fun v => he _ hu hf hs u v
  have hy : Antitone (D.realSlots (X (b - 1))) := by
    rw [singleton_realSlots]; exact (hX.2 _).antitone
  have hyl (q) (hq : q ∈ dominantPairs (sourceLabels S)) :
      1 + 1 ≤ D.realSlots (X (b - 1)) q.1 - D.realSlots (X (b - 1)) q.2 := by
    have hlt := (mem_dominantPairs.mp hq).1
    rw [singleton_realSlots, show (1 : ℝ) + 1 = 2 by norm_num]
    exact le_trans (show (2 : ℝ) ≤ b + 2 by simp)
      ((hX.1.1 (b - 1)).1.1 _ _ hlt (by change q.1.val < b - 1; omega)).le
  have hpoly (I) (hi : I ⊆ J) (i) : IsPolynomiallyBoundedCoefficient (fun v =>
      wallMultiplier I t (D.planeParameter (X (b - 1)) v) * g i (D.planeParameter (X (b - 1)) v)) := by
    obtain ⟨G, hreg, hG'⟩ := hG.multiplier_segment one_pos hy hy
      (hi.trans ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _))) t
      (fun q h => hyl q (Finset.mem_sdiff.mp h).1) hyl
    simpa only [hG'] using hreg.left i
  obtain ⟨V', w', hw', hm⟩ := exists_gram_of_wallMultiplier hc
    (HeightIntervalChart.datumSingletonChart_matches d hb) hf hs ht hpoly w hw hpair
    (gramWallBound k 1) gramWallBound_translate
    (hg.1.complete.suffix_path_bound hc hX hk heq hf hs j h t)
  simpa using strict_of_gramWallBound w' hw' hm

/-- In three or more blocks the penultimate exponent satisfies the strict
bound regardless of repeated parameters and the order of the real parts. -/
theorem HasDatumPacketEvaluation.penultimate_bound
    (H : HasDatumPacketEvaluation d hd S φ s) (hb : 3 ≤ b) (k : Fin b) (hk : k.val + 2 = b) :
    (s k).re < 1 / 2 := by
  apply H.strict_suffix_bound k ⟨⟨0,by omega⟩,show 0 < k.val by omega⟩
  apply Finset.card_le_one.mpr
  intro p hp q hq
  obtain ⟨hp',hkp⟩ := Finset.mem_filter.mp hp
  obtain ⟨hq',hkq⟩ := Finset.mem_filter.mp hq
  have hpq := (mem_matchedUnitPairs.mp hp').1
  have hqq := (mem_matchedUnitPairs.mp hq').1
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

end Langlands.Global.GeneralLinearResidual
