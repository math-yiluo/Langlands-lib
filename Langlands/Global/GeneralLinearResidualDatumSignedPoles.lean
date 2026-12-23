import Langlands.Global.GeneralLinearResidualDatumSignedSegments
import Langlands.Global.GeneralLinearResidualDatumDyadicMass

/-! # The pole count with cancellation at equal inducing factors -/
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

variable {F : Type} [Field F] [NumberField F] {a : ℕ} {d : Fin b → ℕ}
    {hd : ∑ i, (d i + 1) = a + 1}
namespace DatumGramContour
variable {C : DatumGramContour F a d hd} {g : Fin C.l → (Fin b → ℂ) → ℂ}
    {D : HeightIntervalChart b} {y : D.Centre} {f : (Fin b → ℝ) → ℂ}

variable {hc : C.HasCorootChart}

theorem HasSignedSegments.concentration {r : D.Centre} {N : ℕ}
    (H : C.HasSignedSegments hc f g L s (fun T : ℝ => (1 + T⁻¹) • r) y N)
    (hq : (matchedUnitPairs L s).card - 2 * (matchedEqualPairs L s).card < D.k - 1)
    (hD : D.MatchesRanks d)
    (ho : ∀ T : ℝ, 1 ≤ T → D.HasOrbitIsometries ((1 + T⁻¹) • r) L s)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f)
    (hx : ∀ T : ℝ, 1 ≤ T → ∀ i, D.realSlots ((1 + T⁻¹) • r) i = (1 + T⁻¹) * (s i).re)
    (z : D.Centre) (hz : ∀ i, (s i).im = z.val (D.slots i).1) :
    ∃ K, D.groupedEntry y (C.blockSum hc f g) ∈
      concentrationGram s K (D.k + N + 2 * (matchedEqualPairs L s).card) := by
  let q := (matchedUnitPairs L s).card
  let x := fun T : ℝ => (1 + T⁻¹) • r
  let H₀ := fun i T => C.weightedPlaneKernel i D f (x T) (fun v => g i (D.planeParameter (x T) v))
  have hi (i : Fin C.l) (T : ℝ) (ht : 1 ≤ T) : Integrable (H₀ i T) := by
    obtain ⟨hm, M, n, hM, hn⟩ := (H.1.1 T ht).left i
    exact C.integrable_weightedPlaneKernel hf hs i D hD (x T) hm.aestronglyMeasurable hM n hn
  have hg (i : Fin C.l) : D.HasScaledPlaneGrowth x (H₀ i) q N := by
    obtain ⟨M, hm, hM⟩ := laplaceWeight_dilated_decay 0 hD (by omega) hf hs i r
    simp only [pow_zero, one_mul] at hM
    obtain ⟨A, ha, hA⟩ := H.1.2 i
    refine ⟨M * A, by positivity, fun T ht v => ?_⟩
    unfold H₀ weightedPlaneKernel
    rw [norm_mul, mul_assoc M, mul_assoc M]
    exact mul_le_mul (hM T ht v) (hA T ht v) (norm_nonneg _) hm
  obtain ⟨K, B, hB⟩ := exists_scaledHeightTilt s
  refine ⟨K, D.mem_concentrationGram_of_orbit z hz hB (x := x) ?_ ho hq (C.weylOrder hc)
    (fun i w => C.laplaceWeight f i w * g i w) hi hg H.2 ?_⟩
  · exact fun T ht v i => (D.planeParameter_re_realSlots _ _ i).trans (hx T ht i)
  intro T ht
  rw [(H.1.1 T ht).entry_eq hc hD hf hs]
  exact D.groupedPlanePairing_eq_sum Finset.univ (x T) (C.weylOrder hc) (fun i => H₀ i T)
    (fun i _ => hi i T ht) (G := fun u v w => C.blockSum hc f g u v (D.planeParameter (x T) w))
    (fun _ _ => Eventually.of_forall fun _ => rfl)

theorem HasDominantBounds.signed_pole_count (H : C.HasDominantBounds g L)
    (h : C.HasEqualitySigns hc g L s) (hrank : ∀ i j, d i = d j)
    (hk : 1 < D.k) (hD : D.MatchesRanks d)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f)
    (hr : Antitone (fun i => (s i).re)) (r z : D.Centre)
    (ho : ∀ T : ℝ, 1 ≤ T → D.HasOrbitIsometries ((1 + T⁻¹) • r) L s)
    (hx : ∀ T : ℝ, 1 ≤ T → ∀ i, D.realSlots ((1 + T⁻¹) • r) i = (1 + T⁻¹) * (s i).re)
    (hz : ∀ i, (s i).im = z.val (D.slots i).1)
    (hy : Antitone (D.realSlots y)) (hyl : ∀ p ∈ dominantPairs L, 2 ≤ D.realSlots y p.1 - D.realSlots y p.2)
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {v : Y → V}
    (w : V) (hp : ∀ u, ⟪w, v u⟫_ℂ = heightShiftCharacter u s)
    {m : ℂ} (he : (fun u t => ⟪v u, v t⟫_ℂ) = m • D.groupedEntry y (C.blockSum hc f g)) :
    D.k - 1 + 2 * (matchedEqualPairs L s).card ≤ (matchedUnitPairs L s).card := by
  by_contra! hsmall
  have hq : (matchedUnitPairs L s).card - 2 * (matchedEqualPairs L s).card < D.k - 1 := by omega
  let J := (dominantPairs L).filter fun p => s p.1 - s p.2 ≠ 1
  have hJ : J ⊆ dominantPairs L := Finset.filter_subset _ _
  have heq : dominantPairs L \ J = matchedUnitPairs L s := by
    ext p
    simp only [J, Finset.mem_sdiff, Finset.mem_filter, matchedUnitPairs]
    tauto
  obtain ⟨t, ht⟩ := exists_wallMultiplier_ne_zero (J := J) (s := s)
    (fun _ h => (Finset.mem_filter.mp h).2)
  obtain ⟨G, N, hG, hg⟩ := H.signed_segments h hrank hf hs hr (x := fun T : ℝ => (1 + T⁻¹) • r)
    hx hy hyl hJ heq t
  obtain ⟨K, hK⟩ := hG.concentration hq hD ho hf hs hx z hz
  suffices ∃ (v' : Y → V) (w' : V), (∀ u, ⟪w', v' u⟫_ℂ = heightShiftCharacter u s) ∧
      (fun u t => ⟪v' u, v' t⟫_ℂ) ∈ concentrationGram s K (D.k + N + 2 * (matchedEqualPairs L s).card) by
    obtain ⟨v', w', hp', hmem⟩ := this
    exact not_mem_concentrationGram w' hp' hmem
  refine exists_gram_of_wallMultiplier hc hD hf hs ht ?_ w hp he _
    (fun _ h => concentrationGram_translate h) ?_
  · intro I hI i
    have hy' (p) (hh : p ∈ dominantPairs L) : 1 + 1 ≤ D.realSlots y p.1 - D.realSlots y p.2 := by
      linarith [hyl p hh]
    obtain ⟨G', hreg, hG'⟩ := H.multiplier_segment one_pos hy hy (hI.trans hJ) t
      (fun p h => hy' p (Finset.mem_sdiff.mp h).1) hy'
    simpa only [hG'] using hreg.left i
  · simpa only [HeightIntervalChart.groupedEntry, blockSum, hg] using hK

end DatumGramContour

open DatumGramContour
variable [CompactSpace (AdeleQuotient F)] {S : ∀ i, CuspidalOperatorRealization F (d i)}
    {φ : AdelicGL F (a + 1) → ℂ}

/-- In every coroot chart, one may choose an inversion continuation with
local sign reversal at the equal labelled coordinates of `s`. -/
def HasSignedContinuation (d : Fin b → ℕ) (hd : ∑ i, (d i + 1) = a + 1)
    (S : ∀ i, CuspidalOperatorRealization F (d i)) (φ : AdelicGL F (a + 1) → ℂ) (s : Z) : Prop :=
  ∀ (hb : 0 < b) (C : DatumGramContour F a d hd) (hc : C.HasCorootChart),
    ∃ g R, C.IsInversionContinuation hc hb φ (sourceLabels S) g R ∧
      C.HasEqualitySigns hc g (sourceLabels S) s

theorem HasDatumPacketEvaluation.signed_pole_count (H : HasDatumPacketEvaluation d hd S φ s)
    (hb : 1 < b) (hr : Antitone (fun i => (s i).re)) (hsign : HasSignedContinuation d hd S φ s) :
    b - 1 + 2 * (matchedEqualPairs (sourceLabels S) s).card ≤ (matchedUnitPairs (sourceLabels S) s).card := by
  have hb' : 0 < b := by omega
  have hrank := H.equalRanks
  have hmem (x : Y) (hx : ∑ i, x i = 0) : x ∈ DatumCentreSpace d := by
    let k : Fin b := ⟨0, hb'⟩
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
  obtain ⟨g, R, hg, hsg⟩ := hsign hb' C hc
  obtain ⟨X, m, hX, _, hu, hinit⟩ := hg.initialPath hS hφ 2 1 one_pos
  obtain ⟨hint, hav⟩ := hinit f hf hs
  let D := datumSingletonChart d hb'
  have hG := hasDominantBounds_iff.mpr ⟨_, hg.1.complete⟩
  let V := projectedDatumPacket F a d hd hS hφ hf hs
  have hpair : (fun u v => ⟪V u, V v⟫_ℂ) = ((c : ℂ) * (m : ℂ)) •
      D.groupedEntry (X (b - 1)) (C.blockSum hc f g) := by
    rw [mul_smul, ← hav, ← C.initialPairing_eq_averagedPairing hc hint]
    exact funext fun u => funext fun v => he _ hu hf hs u v
  refine hG.signed_pole_count hsg hrank hb (HeightIntervalChart.datumSingletonChart_matches d hb')
    hf hs hr r z ?_ ?_ (fun _ => rfl) ?_ ?_ w hp hpair
  · intro T _
    apply HeightIntervalChart.singleton_orbit_isometries hb' hrank
    intro e i
    change (1 + T⁻¹) * (s (e.val i)).re = (1 + T⁻¹) * (s i).re
    rw [(e.property i).2]
  · intro T _ i
    rw [singleton_realSlots]
    rfl
  · rw [singleton_realSlots]; exact (hX.2 _).antitone
  · intro p h
    have hlt := (mem_dominantPairs.mp h).1
    rw [singleton_realSlots]
    exact ((hX.1.1 (b - 1)).1.1 _ _ hlt (by change p.1.val < b - 1; omega)).le

theorem HasDatumPacketEvaluation.speh_of_ordered_signs (H : HasDatumPacketEvaluation d hd S φ s)
    (hb : 1 < b) (hr : Antitone (fun i => (s i).re)) (hsign : HasSignedContinuation d hd S φ s) :
    HasResidualSpehShape F d (datumNormTwists F S s) :=
  H.speh_of_matched_counts hb (H.signed_pole_count hb hr hsign)

end Langlands.Global.GeneralLinearResidual
