import Langlands.Global.GeneralLinearResidualDatumDyadicEntry
import Langlands.Global.GeneralLinearResidualDatumSuccessivePairs

/-! # Strict bound at the last possible start of a unit gap -/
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
open DatumGramContour
variable {b : ℕ} {α : Type*} {L : Fin b → α} {k : Fin b} {s : Fin b → ℂ}

/-- All matched unit gaps begin at or before `k`. -/
def BoundsUnitStarts (L : Fin b → α) (s : Fin b → ℂ) (k : Fin b) : Prop :=
  ∀ q ∈ matchedUnitPairs L s, q.1 ≤ k

variable {F : Type} [Field F] [NumberField F] {a : ℕ} {d : Fin b → ℕ}
    {hd : ∑ i, (d i + 1) = a + 1}

private theorem BoundsUnitStarts.profile (h : BoundsUnitStarts L s k) (hb : 0 < b)
    (hk : ∃ i, i < k) (heq : ∀ i j, d i = d j) :
    ∃ r : DatumCentreSpace d, Antitone r.val ∧ IsDyadicProfile r.val k 1 ∧
      (∀ q ∈ matchedUnitPairs L s, 1 ≤ r.val q.1 - r.val q.2) ∧
      (∀ q ∈ matchedUnitPairs L s, q.1 ≠ k → 2 ≤ r.val q.1 - r.val q.2) := by
  let D := datumSingletonChart d hb
  let z : Fin b → ℝ := fun i => if i ≤ k then ((b : ℝ) + 2) * ((k.val : ℝ) - i.val) + 1 else 0
  let x : DatumCentreSpace d := D.centreOfHeights z
  have hx (i j) : x.val i - x.val j = z i - z j := D.centreOfHeights_sub z i j
  have hstep (i j : Fin b) (hij : i < j) : (i.val : ℝ) + 1 ≤ j.val := by
    exact_mod_cast (show i.val + 1 ≤ j.val from hij)
  have hg (i j : Fin b) (hi : i < k) (hij : i < j) : (b : ℝ) + 2 ≤ x.val i - x.val j := by
    rw [hx]
    unfold z
    rw [ite_eq_left hi.le]
    split_ifs with hj
    · nlinarith [mul_le_mul_of_nonneg_left (hstep i j hij) (show 0 ≤ (b : ℝ) + 2 by positivity)]
    · nlinarith [mul_le_mul_of_nonneg_left (hstep i k hi) (show 0 ≤ (b : ℝ) + 2 by positivity)]
  have hanti : Antitone x.val := by
    intro i j hij
    rcases hij.eq_or_lt with rfl|hij
    · exact le_rfl
    by_cases hi : i < k
    · linarith [hg i j hi hij, Nat.cast_nonneg (α := ℝ) b]
    apply sub_nonneg.mp
    rw [hx]
    unfold z
    rw [ite_eq_right ((le_of_not_gt hi).trans_lt hij).not_ge]
    split_ifs with hik
    · rw [le_antisymm hik (le_of_not_gt hi)]; simp
    · simp
  have htail (i : Fin b) (hi : k < i) : x.val k - x.val i = 1 := by
    rw [hx]; simp [z, hi.not_ge]
  have hwidth (i : Fin b) : x.val k - x.val i ≤ 1 := by
    rcases le_or_gt i k with hi|hi
    · linarith [hanti hi]
    · exact (htail i hi).le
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
  refine ⟨x, hanti, ⟨by simpa using hn, fun i => by simpa using hwidth i⟩, ?_, ?_⟩
  · intro q hq
    have hl := (mem_matchedUnitPairs.mp hq).1
    rcases (h q hq).eq_or_lt with he|hi
    · rw [he]; exact (htail _ (he ▸ hl)).ge
    · linarith [hg _ _ hi hl, Nat.cast_nonneg (α := ℝ) b]
  · intro q hq hne
    have hi := lt_of_le_of_ne (h q hq) hne
    linarith [hg _ _ hi (mem_matchedUnitPairs.mp hq).1, Nat.cast_nonneg (α := ℝ) b]

variable [CompactSpace (AdeleQuotient F)] {S : ∀ i, CuspidalOperatorRealization F (d i)}
    {φ : AdelicGL F (a + 1) → ℂ}
namespace HasDatumPacketEvaluation
variable (H : HasDatumPacketEvaluation d hd S φ s)
include H

theorem strict_of_dyadic_profile (hb' : 1 < b) {r : DatumCentreSpace d} {p : ℝ}
    (hr : Antitone r.val) (hp : IsDyadicProfile r.val k p)
    (hI : ∀ q ∈ matchedUnitPairs (sourceLabels S) s, 1 ≤ r.val q.1 - r.val q.2)
    (hfar : ∀ q ∈ matchedUnitPairs (sourceLabels S) s, q.1 ≠ k → 2 ≤ r.val q.1 - r.val q.2) :
    p * (s k).re < 1 / 2 := by
  have hb : 0 < b := by omega
  let J := (dominantPairs (sourceLabels S)).filter fun q => s q.1 - s q.2 ≠ 1
  have hJ : J ⊆ dominantPairs (sourceLabels S) := Finset.filter_subset _ _
  have hrem : dominantPairs (sourceLabels S) \ J = matchedUnitPairs (sourceLabels S) s := by
    ext q
    simp only [J, Finset.mem_sdiff, Finset.mem_filter, matchedUnitPairs]
    tauto
  obtain ⟨t, ht⟩ := exists_wallMultiplier_ne_zero (J := J) (s := s)
    (fun _ h => (Finset.mem_filter.mp h).2)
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
      (hi.trans hJ) t (fun q h => hyl q (Finset.mem_sdiff.mp h).1) hyl
    simpa only [hG'] using hreg.left i
  have hx (T : ℝ) (_ : 1 ≤ T) (i : Fin b) :
      D.realSlots ((1 + T⁻¹) • r) i = (1 + T⁻¹) * r.val i := by rw [singleton_realSlots]; rfl
  obtain ⟨G,hseg,hend⟩ := hG.pole_segments hr (x := fun T : ℝ => (1 + T⁻¹) • r) hx hy
    (fun q h => by linarith [hyl q h]) hJ (by rw [hrem]; exact hI) t
  rw [hrem] at hseg
  have hmem := hseg.mem_dyadicGram hc hb' hf hs hp hI hfar
  dsimp only [D] at hend
  obtain ⟨V', w', hw', hm⟩ := exists_gram_of_wallMultiplier hc
    (HeightIntervalChart.datumSingletonChart_matches d hb) hf hs ht hpoly w hw hpair
    (dyadicGram k p (b - 1)) dyadicGram_translate
    (by simpa only [HeightIntervalChart.groupedEntry, blockSum, hend] using hmem)
  exact strict_of_dyadicGram w' hw' hm

/-- If the suffix strictly after an interior slot contains no matched unit
pair then the real part in that slot is strictly less than one half. -/
theorem strict_of_boundsUnitStarts (k : Fin b) (hk : ∃ i, i < k)
    (h : BoundsUnitStarts (sourceLabels S) s k) : (s k).re < 1 / 2 := by
  have hb : 1 < b := by obtain ⟨i,hi⟩ := hk; omega
  obtain ⟨r,hr,hp,hI,hfar⟩ := h.profile (by omega) hk H.equalRanks
  simpa using H.strict_of_dyadic_profile hb hr hp hI hfar

/-- At least three blocks force two matched pairs in succession, even
when the inducing data have repetitions. -/
theorem successive (hb : 3 ≤ b) : HasSuccessiveUnitPairs (sourceLabels S) s := by
  by_contra hn
  obtain ⟨k,l,hm,hc⟩ := (H.resonance (by omega)).exists_cut hn
  obtain ⟨_,_,hb'⟩ := H.balanced_cut hm hc
  have hk : ∃ i, i < k := ⟨⟨0,by omega⟩,show 0 < k.val by omega⟩
  exact (H.strict_of_boundsUnitStarts k hk (fun q hq => (hc q hq).1)).ne (H.half_step_of_cut hm hc).1

end HasDatumPacketEvaluation
end Langlands.Global.GeneralLinearResidual
