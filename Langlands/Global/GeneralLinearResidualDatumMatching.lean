import Langlands.Global.GeneralLinearResidualDatumResonance

/-! # Matching both arguments of the packet Gram form -/
noncomputable section
open MeasureTheory NumberField CategoryTheory AlgebraicGeometry
open scoped InnerProductSpace ComplexConjugate Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000
namespace Langlands.Global.GeneralLinearResidual
open GroupScheme GroupScheme.GeneralLinear AdelicGroupPoints GeneralLinearGroupPoints
open Langlands.Analysis Langlands.Automorphic Langlands.Unramified RestrictionSplitCentre
open Langlands.Automorphic.DiscreteHeckeIsolation
open CuspidalPairPoles (IsTrivialOnSplitCentre)
attribute [local instance] discreteHeckeGeneralLinearIsAffine discreteHeckeGeneralLinearLocallyOfFiniteType
variable {b : ℕ} {s : Fin b → ℂ} {j h : Fin b}
local notation "Y" => (Fin b → ℝ)
local notation "Z" => (Fin b → ℂ)
local notation "K" => ((Fin b → ℝ) → (Fin b → ℝ) → ℂ)

/-- The source pair and its reversed image must both have unit gap at the
same exponent. Only the source labels are tested. -/
def MatchesDatumWall {α : Type*} (L : Fin b → α) (s : Z) (w : Equiv.Perm (Fin b))
    (j h : Fin b) : Prop :=
  j < h ∧ L j = L h ∧ s j - s h = 1 ∧ w h < w j ∧ s (w h) - s (w j) = 1

theorem HeightIntervalChart.planeEntry_separating_right (B : HeightIntervalChart b)
    (x : B.Centre) (τ : Equiv.Perm (Fin b)) (G : IntervalCentreEuclideanSpace B.m B.d → ℂ)
    (hgap : ∀ v, B.planeParameter x v j - B.planeParameter x v h = 1)
    (hn : s (τ.symm h) - s (τ.symm j) ≠ 1) :
    HasSeparatingShift s (B.planeEntry x τ G) := by
  obtain ⟨p, q, hq, hp⟩ := exists_pair_shift hn
  refine ⟨p, q, hq, Or.inr ?_⟩
  intro y z
  unfold planeEntry
  rw [← integral_conj, ← integral_conj, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with v
  have he := hp (fun i => -conj (B.planeParameter x v (τ i))) (by
    simp only [Equiv.apply_symm_apply, neg_sub_neg, ← map_sub, hgap, map_one])
  simp only [map_mul, weylHeightTest_conj, heightShiftCharacter_add, Pi.mul_apply, he]
  ring

variable {F : Type} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]
    {a : ℕ} {d : Fin b → ℕ} {hd : ∑ i, (d i + 1) = a + 1}
    {S : ∀ i, CuspidalOperatorRealization F (d i)} {φ : AdelicGL F (a + 1) → ℂ}
namespace DatumGramContour
variable {C : DatumGramContour F a d hd} {hc : C.HasCorootChart} {hb : 0 < b}
    {g R : Fin C.l → (Fin b → ℂ) → ℂ} {f : (Fin b → ℝ) → ℂ}
    {A η : ℝ} {X : ℕ → DatumCentreSpace d} {W : Submodule ℂ ((Fin b → ℝ) → (Fin b → ℝ) → ℂ)}
    {v : (Fin b → ℝ) → (Fin b → ℝ) → ℂ}

theorem IsPathJump.mem_of_matching
    {k : ↥((datumSingletonChart d hb).joinTargets (sourceLabels S) j)}
    (H : C.IsPathJump hc g (D := datumSingletonChart d hb) (sourceLabels S) X S f A η j k v)
    (hg : C.IsInversionNumerator hc g (sourceLabels S) R)
    (hX : (datumSingletonChart d hb).IsOrderedPath X A η)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f)
    (hw : ∀ G, HasSeparatingShift s G → G ∈ W)
    (hm : ∀ (i : Fin C.l), MatchesDatumWall (sourceLabels S) s (C.weylSlot hc i) j k.val →
      ∀ (B : HeightIntervalChart b) (x : B.Centre),
        (∀ t, B.planeParameter x t j - B.planeParameter x t k.val = 1) →
        B.planeEntry x (C.weylOrder hc i) (C.weightedPlaneKernel i B f x
          (fun t => inversionResidue (sourceLabels S) (C.weylSlot hc i) (R i) j k.val
            (B.planeParameter x t))) ∈ W) : v ∈ W := by
  by_cases hj : s j - s k.val = 1
  · obtain ⟨u, c, r, M, B, y, l, σ, _, he, hB, _, hC, _, _, rfl⟩ := H
    obtain ⟨z, hz, ht⟩ := dominantWall_of_crossingChart hX M k.property he hC
    have hgap := fun t => (ht t).2
    have hy := fun t => (ht t).1
    rw [hg.complete.joinedBlockEntry_eq hz hy hc hb hgap,
      hg.dominantEntry_eq_sum (B.matchesRanks_of_labels S hB) hz hy hgap hf hs]
    apply Submodule.smul_mem
    apply Submodule.smul_mem
    refine Submodule.sum_mem _ fun i hi => ?_
    obtain ⟨hlt, heq⟩ := HeightIntervalChart.mem_joinTargets.mp k.property
    by_cases hh : s (C.weylSlot hc i k.val) - s (C.weylSlot hc i j) = 1
    · exact hm i ⟨hlt, heq, hj, (Finset.mem_filter.mp hi).2, hh⟩ _ _ hgap
    · exact hw _ (B.planeEntry_separating_right _ _ _ hgap hh)
  · exact hw _ (H.separating hX hj)

end DatumGramContour
open DatumGramContour

local notation "GL" => groupScheme (Fin (a + 1)) (CommRingCat.of F)
local notation "E" => Lp ℂ 2 (normOneRationalQuotientHaarMeasure F GL)

/-- A submodule test for the Gram form, with a continuation satisfying the
individual inversion cone estimates. -/
theorem HasDatumPacketEvaluation.gram (H : HasDatumPacketEvaluation d hd S φ s)
    (hb : 1 < b) (W : Submodule ℂ K)
    (hzero : ∀ (C : DatumGramContour F a d hd) (hc : C.HasCorootChart) (hb' : 0 < b)
      (g : Fin C.l → Z → ℂ), C.HasDominantBounds g (sourceLabels S) →
      ∀ (f : Y → ℂ), ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
      (datumSingletonChart d hb').groupedEntry 0 (C.blockSum hc f g) ∈ W)
    (hj : ∀ (C : DatumGramContour F a d hd) (hc : C.HasCorootChart) (hb' : 0 < b)
      (g R : Fin C.l → Z → ℂ), C.IsInversionContinuation hc hb' φ (sourceLabels S) g R →
      C.HasConeBounds hc R → ∀ (f : Y → ℂ), ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
      ∀ X : ℕ → DatumCentreSpace d, (datumSingletonChart d hb').IsOrderedPath X 0 (1 / 2) →
      ∀ (j : Fin b) (k : ↥((datumSingletonChart d hb').joinTargets (sourceLabels S) j))
        (v : Y → Y → ℂ),
        C.IsPathJump hc g (D := datumSingletonChart d hb') (sourceLabels S) X S f 0 (1 / 2) j k v →
        v ∈ W) :
    ∃ (V : Y → E) (w : E), (∀ y, ⟪w, V y⟫_ℂ = heightShiftCharacter y s) ∧
      (fun y z => ⟪V y, V z⟫_ℂ) ∈ W := by
  have hb' : 0 < b := by omega
  obtain ⟨hS, hφ, f, hf, hs, w, hp⟩ := H
  obtain ⟨C, hc, c, _, he⟩ := exists_initialPairing F a d hd hS hφ
  obtain ⟨g, R, hg, hr⟩ := (((cuspidalPairGrowth F).orderedPairs hS).initial C hb' hc hS hφ).continueOnCones
  obtain ⟨X, m, hX, _, hu, hinit⟩ := hg.initialPath hS hφ 0 (1 / 2) (by norm_num)
  obtain ⟨hint, hav⟩ := hinit f hf hs
  let V := projectedDatumPacket F a d hd hS hφ hf hs
  refine ⟨V, w, hp, ?_⟩
  have hpair : (fun y z => ⟪V y, V z⟫_ℂ) = (c : ℂ) • C.averagedPairing hc φ f (X (b - 1)) := by
    rw [← C.initialPairing_eq_averagedPairing hc hint]
    exact funext fun y => funext fun z => he _ hu hf hs y z
  rw [hpair, hav]
  apply Submodule.smul_mem
  apply Submodule.smul_mem
  have hG := hasDominantBounds_iff.mpr ⟨_, hg.1.complete⟩
  apply (Submodule.sub_mem_iff_left _ (hzero C hc hb' g hG f hf hs)).mp
  obtain ⟨J, hJ, hsum⟩ := hG.path hc hb' hX le_rfl hf hs (show b - 1 < b by omega)
  rw [hsum]
  exact Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun k _ =>
    hj C hc hb' g R hg hr f hf hs X hX _ k _ (hJ j k)

/-- Every failure of Speh shape needs an interior matching inversion that
cannot be shifted directly in its inversion cone. -/
theorem HasDatumPacketEvaluation.matching_obstruction (H : HasDatumPacketEvaluation d hd S φ s)
    (hb : 1 < b) (hn : ¬ HasResidualSpehShape F d (datumNormTwists F S s)) :
    ∃ (w : Equiv.Perm (Fin b)), (∀ i, d (w i) = d i) ∧ ∃ j h,
      MatchesDatumWall (sourceLabels S) s w j h ∧ ¬ AllowsPairShift (sourceLabels S) w j h ∧
      ¬ ((∀ i, j ≤ i) ∧ ∀ i, i ≤ h) := by
  by_contra h
  let W := evaluatedGramSpan s (HasCommonDatumClass F S)
  have hj := H.gram hb W (fun _ hc hb' _ hG _ hf hs =>
    intervalGramSpan_le_evaluated s _ (hG.zero_mem hc hb' (by omega) hf hs))
  suffices hv : ∃ (V : Y → E) (w : E), (∀ y, ⟪w, V y⟫_ℂ = heightShiftCharacter y s) ∧
      (fun y z => ⟪V y, V z⟫_ℂ) ∈ W by
    obtain ⟨V, w, hp, hm⟩ := hv
    exact hn (of_mem_evaluatedGramSpan w hp hm
      (P := fun z => HasResidualSpehShape F d (datumNormTwists F S z))
      (fun hB e => hB.speh F hb H.choose e))
  apply hj
  intro C hc hb' g R hg hr f hf hs X hX j k v hv
  by_cases he : (∀ i, j ≤ i) ∧ ∀ i, i ≤ k.val
  · exact intervalGramSpan_le_evaluated s _ (hv.mem_of_extremes hg.1.complete hX he.1 he.2 hf hs)
  obtain ⟨u, hu, hsub⟩ := hv.exists_remaining hg.1 hr hX hf hs
  apply (Submodule.sub_mem_iff_left W (show u ∈ W from ?_)).mp
  · exact intervalGramSpan_le_evaluated s _ hsub
  apply hu.mem_of_matching (hg.1.remaining j k.val) hX hf hs (fun _ hsep => hsep.mem _)
  intro i hi B x hgap
  have ha : AllowsPairShift (sourceLabels S) (C.weylSlot hc i) j k.val := by
    by_contra hna
    exact h ⟨_, C.weylSlot_size hc i, j, k.val, hi, hna, he⟩
  have hz : C.remainingTerms hc (sourceLabels S) R j k.val i = 0 := ite_eq_right fun h => h.2 ha
  rw [hz]
  convert W.zero_mem using 1
  funext y z
  simp [HeightIntervalChart.planeEntry, weightedPlaneKernel, inversionResidue]

end Langlands.Global.GeneralLinearResidual
