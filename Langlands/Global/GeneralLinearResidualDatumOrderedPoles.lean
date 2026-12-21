import Langlands.Global.GeneralLinearResidualDatumScaledSegment
import Langlands.Global.GeneralLinearResidualDatumMatchedGrowth

/-! # A dimension lower bound for unit walls at ordered packet evaluations -/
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
variable {b : ℕ} {s : Fin b → ℂ} {α : Type*} {L : Fin b → α}
local notation "Y" => (Fin b → ℝ)
local notation "Z" => (Fin b → ℂ)
local notation "P" => (Fin b × Fin b)

/-- Increasing equally labelled pairs whose unit wall contains the exponent. -/
def matchedUnitPairs (L : Fin b → α) (s : Z) : Finset P :=
  (dominantPairs L).filter fun p => s p.1 - s p.2 = 1

@[simp] theorem mem_matchedUnitPairs {p : P} :
    p ∈ matchedUnitPairs L s ↔ p.1 < p.2 ∧ L p.1 = L p.2 ∧ s p.1 - s p.2 = 1 := by
  simp [matchedUnitPairs, and_assoc]

variable {F : Type} [Field F] [NumberField F] {a : ℕ} {d : Fin b → ℕ}
    {hd : ∑ i, (d i + 1) = a + 1}
namespace DatumGramContour
variable {C : DatumGramContour F a d hd} {g : Fin C.l → (Fin b → ℂ) → ℂ}
    {D : HeightIntervalChart b} {y : D.Centre} {f : (Fin b → ℝ) → ℂ}
local notation "E" => IntervalCentreEuclideanSpace D.m D.d
local notation "eD" => intervalCentreEuclideanEquiv D.m D.d D.hm

private theorem laplaceWeight_dilated (hD : D.MatchesRanks d) (hk : 0 < D.k - 1)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) (i : Fin C.l) (r : D.Centre) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ T : ℝ, 1 ≤ T → ∀ v,
      ‖C.laplaceWeight f i (D.planeParameter ((1 + T⁻¹) • r) v)‖ ≤ M := by
  have hex : ∃ (u : E) (a : ℝ), ‖u‖ = 1 ∧ 0 ≤ a ∧ a • (eD).symm u = r := by
    by_cases hr : (0 : D.Centre) = r
    · have : Nontrivial E := Module.finrank_pos_iff.mp (D.finrank_plane ▸ hk)
      obtain ⟨v, hv⟩ := exists_ne (0 : E)
      exact ⟨‖v‖⁻¹ • v, 0, by rw [norm_smul, Real.norm_of_nonneg (by positivity),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)], le_rfl, by rw [zero_smul, hr]⟩
    obtain ⟨u, a, hu, ha, he, _⟩ := D.exists_segmentCentre hr
    exact ⟨u, a, hu, ha.le, by simpa only [HeightIntervalChart.segmentCentre, zero_add] using he⟩
  obtain ⟨u, a, hu, ha, he⟩ := hex
  obtain ⟨M, hm, hM⟩ := C.laplaceWeight_strip hf hs i D hD r hu 0 a 0
  refine ⟨M, hm, fun T ht v => ?_⟩
  have ht' : 0 < T := one_pos.trans_le ht
  let e := unitLineCoordinates u hu
  have hb : T⁻¹ * a ∈ Icc (0 : ℝ) a := ⟨by positivity,
    mul_le_of_le_one_left ha (inv_le_one_of_one_le₀ ht)⟩
  have h := hM (e.symm v).1 (((T⁻¹ * a : ℝ) : ℂ) + (e.symm v).2 * Complex.I) (by simpa using hb)
  have heq : r + (T⁻¹ * a) • (eD).symm u = (1 + T⁻¹) • r := by
    rw [mul_smul, he, add_smul, one_smul]
  simpa only [pow_zero, one_mul, e, D.lineParameter_eq_planeParameter r hu (T⁻¹ * a) v, heq] using h

theorem HasScaledSegments.concentration {r : D.Centre} {q N : ℕ}
    (H : C.HasScaledSegments g (fun T : ℝ => (1 + T⁻¹) • r) y q N) (hq : q < D.k - 1)
    (hc : C.HasCorootChart) (hD : D.MatchesRanks d)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f)
    (hx : ∀ T : ℝ, 1 ≤ T → ∀ i, D.realSlots ((1 + T⁻¹) • r) i = (1 + T⁻¹) * (s i).re)
    (z : D.Centre) (hz : ∀ i, (s i).im = z.val (D.slots i).1) :
    ∃ K, D.groupedEntry y (C.blockSum hc f g) ∈ concentrationGram s K (D.k + N) := by
  let x := fun T : ℝ => (1 + T⁻¹) • r
  let H₀ := fun i T => C.weightedPlaneKernel i D f (x T) (fun v => g i (D.planeParameter (x T) v))
  have hi (i : Fin C.l) (T : ℝ) (ht : 1 ≤ T) : Integrable (H₀ i T) := by
    obtain ⟨hm, M, n, hM, hn⟩ := (H.1 T ht).left i
    exact C.integrable_weightedPlaneKernel hf hs i D hD (x T) hm.aestronglyMeasurable hM n hn
  have hg (i : Fin C.l) : D.HasScaledPlaneGrowth x (H₀ i) q N := by
    obtain ⟨M, hm, hM⟩ := laplaceWeight_dilated hD ((Nat.zero_le q).trans_lt hq) hf hs i r
    obtain ⟨A, ha, hA⟩ := H.2 i
    refine ⟨M * A, by positivity, fun T ht v => ?_⟩
    unfold H₀ weightedPlaneKernel
    rw [norm_mul, mul_assoc M, mul_assoc M]
    exact mul_le_mul (hM T ht v) (hA T ht v) (norm_nonneg _) hm
  obtain ⟨K, B, hB⟩ := exists_scaledHeightTilt s
  refine ⟨K, D.mem_concentrationGram_of_planeEntries x (C.weylOrder hc) H₀ hB ?_ hi _
    (fun i => D.tendsto_concentrationMass s z hz x _ (hg i) hq) ?_⟩
  · exact fun T ht v i => (D.planeParameter_re_realSlots _ _ i).trans (hx T ht i)
  intro T ht
  rw [(H.1 T ht).entry_eq hc hD hf hs]
  exact D.groupedPlanePairing_eq_sum Finset.univ (x T) (C.weylOrder hc) (fun i => H₀ i T)
    (fun i _ => hi i T ht) (G := fun u v w => C.blockSum hc f g u v (D.planeParameter (x T) w))
    (fun _ _ => Eventually.of_forall fun _ => rfl)

theorem HasDominantBounds.pole_count (H : C.HasDominantBounds g L)
    (hc : C.HasCorootChart) (hD : D.MatchesRanks d)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f)
    (hr : Antitone (fun i => (s i).re)) (r z : D.Centre)
    (hx : ∀ T : ℝ, 1 ≤ T → ∀ i, D.realSlots ((1 + T⁻¹) • r) i = (1 + T⁻¹) * (s i).re)
    (hz : ∀ i, (s i).im = z.val (D.slots i).1)
    (hy : Antitone (D.realSlots y)) (hyl : ∀ p ∈ dominantPairs L, 2 ≤ D.realSlots y p.1 - D.realSlots y p.2)
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {v : Y → V}
    (w : V) (hp : ∀ u, ⟪w, v u⟫_ℂ = heightShiftCharacter u s)
    {m : ℂ} (he : (fun u t => ⟪v u, v t⟫_ℂ) = m • D.groupedEntry y (C.blockSum hc f g)) :
    D.k - 1 ≤ (matchedUnitPairs L s).card := by
  by_contra! hq
  let J := (dominantPairs L).filter fun p => s p.1 - s p.2 ≠ 1
  have hJ : J ⊆ dominantPairs L := Finset.filter_subset _ _
  have heq : dominantPairs L \ J = matchedUnitPairs L s := by
    ext p
    simp only [J, Finset.mem_sdiff, Finset.mem_filter, matchedUnitPairs]
    tauto
  obtain ⟨t, ht⟩ := exists_wallMultiplier_ne_zero (J := J) (s := s)
    (fun _ h => (Finset.mem_filter.mp h).2)
  obtain ⟨G, N, hG, hg⟩ := H.scaled_segments hr (x := fun T : ℝ => (1 + T⁻¹) • r)
    hx hy hyl hJ (by rw [heq]; exact fun _ h => (mem_matchedUnitPairs.mp h).2.2) t
  rw [heq] at hG
  obtain ⟨K, hK⟩ := hG.concentration hq hc hD hf hs hx z hz
  suffices ∃ (v' : Y → V) (w' : V), (∀ u, ⟪w', v' u⟫_ℂ = heightShiftCharacter u s) ∧
      (fun u t => ⟪v' u, v' t⟫_ℂ) ∈ concentrationGram s K (D.k + N) by
    obtain ⟨v', w', hp', hmem⟩ := this
    exact not_mem_concentrationGram w' hp' hmem
  refine exists_gram_of_wallMultiplier hc hD hf hs ht ?_ w hp he _
    (fun _ h => concentrationGram_translate h) ?_
  · intro I hI i
    have hy' (p) (h : p ∈ dominantPairs L) : 1 + 1 ≤ D.realSlots y p.1 - D.realSlots y p.2 := by
      linarith [hyl p h]
    obtain ⟨G', hreg, hG'⟩ := H.multiplier_segment one_pos hy hy (hI.trans hJ) t
      (fun p h => hy' p (Finset.mem_sdiff.mp h).1) hy'
    simpa only [hG'] using hreg.left i
  · simpa only [HeightIntervalChart.groupedEntry, blockSum, hg] using hK

end DatumGramContour

open DatumGramContour
variable [CompactSpace (AdeleQuotient F)] {S : ∀ i, CuspidalOperatorRealization F (d i)}
    {φ : AdelicGL F (a + 1) → ℂ}

theorem HasDatumPacketEvaluation.ordered_pole_count (H : HasDatumPacketEvaluation d hd S φ s)
    (hr : Antitone (fun i => (s i).re)) : b - 1 ≤ (matchedUnitPairs (sourceLabels S) s).card := by
  by_cases hb : 0 < b
  swap
  · omega
  have hmem (x : Y) (hx : ∑ i, x i = 0) : x ∈ DatumCentreSpace d := by
    let k : Fin b := ⟨0, hb⟩
    rw [LinearMap.mem_ker, intervalCentreForm_apply]
    calc
      _ = ∑ i, ((d k + 1 : ℕ) : ℝ) * x i :=
        Finset.sum_congr rfl fun i _ => by rw [one_mul, H.equalRanks i k]
      _ = 0 := by rw [← Finset.mul_sum, hx, mul_zero]
  let r : DatumCentreSpace d := ⟨fun i => (s i).re, hmem _ (by
    rw [← Complex.re_sum, H.sum_eq_zero, Complex.zero_re])⟩
  let z : DatumCentreSpace d := ⟨fun i => (s i).im, hmem _ (by
    rw [← Complex.im_sum, H.sum_eq_zero, Complex.zero_im])⟩
  obtain ⟨hS, hφ, f, hf, hs, w, hp⟩ := H
  obtain ⟨C, hc, c, _, he⟩ := exists_initialPairing F a d hd hS hφ
  obtain ⟨g, R, hg⟩ := (cuspidalPairGrowth F).inversion hb hS hφ C hc
  obtain ⟨X, m, hX, _, hu, hinit⟩ := hg.initialPath hS hφ 2 1 one_pos
  obtain ⟨hint, hav⟩ := hinit f hf hs
  let D := datumSingletonChart d hb
  have hG := hasDominantBounds_iff.mpr ⟨_, hg.1.complete⟩
  let V := projectedDatumPacket F a d hd hS hφ hf hs
  have hpair : (fun u v => ⟪V u, V v⟫_ℂ) = ((c : ℂ) * (m : ℂ)) •
      D.groupedEntry (X (b - 1)) (C.blockSum hc f g) := by
    rw [mul_smul, ← hav, ← C.initialPairing_eq_averagedPairing hc hint]
    exact funext fun u => funext fun v => he _ hu hf hs u v
  refine hG.pole_count hc (HeightIntervalChart.datumSingletonChart_matches d hb) hf hs hr r z
    ?_ (fun _ => rfl) ?_ ?_ w hp hpair
  · intro T _ i
    rw [singleton_realSlots]
    rfl
  · rw [singleton_realSlots]; exact (hX.2 _).antitone
  · intro p h
    have hlt := (mem_dominantPairs.mp h).1
    rw [singleton_realSlots]
    exact ((hX.1.1 (b - 1)).1.1 _ _ hlt (by change p.1.val < b - 1; omega)).le

end Langlands.Global.GeneralLinearResidual
