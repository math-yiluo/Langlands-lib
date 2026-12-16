import Langlands.Global.GeneralLinearResidualDatumResidueShift

/-! # Continuity and measurability of residue coefficients -/
noncomputable section
open Filter Langlands.Analysis MeasureTheory Set Submodule NumberField Metric
open scoped Topology
open Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace Langlands.Global.GeneralLinearResidual
variable {b : ℕ}
local notation "Y" => (Fin b → ℝ)
local notation "Z" => (Fin b → ℂ)

namespace HeightIntervalChart.SingletonMove
variable {D : HeightIntervalChart b} (M : D.SingletonMove)

/-- The product left after removing the crossed singleton gap. -/
def otherGaps (h : Fin D.k) (s : Z) : ℂ :=
  ∏ i ∈ (D.alignedCrossings M.t M.P).erase h, D.singletonGap M.j i s

theorem continuous_otherGaps (h : Fin D.k) : Continuous (M.otherGaps h) := by
  unfold otherGaps singletonGap
  fun_prop

theorem otherGaps_ne_zero {h : Fin D.k} (hh : h ∈ D.alignedCrossings M.t M.P)
    (v : IntervalCentreEuclideanSpace D.m D.d) :
    M.otherGaps h (D.crossingParameter M.x M.hu M.j h M.c v) ≠ 0 := by
  let w := ((unitLineCoordinates M.u M.hu).symm v).1
  let ζ := singletonLinePole D.hm M.x M.j M.c h w
  refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
  obtain ⟨hih, hi⟩ := Finset.mem_erase.mp hi
  have hij : i ≠ M.j := by rintro rfl; exact M.notMem_crossings hi
  change D.singletonGap M.j i (D.lineParameter M.x M.u w ζ) ≠ 0
  rw [D.singletonGap_lineParameter, singletonLineFactor_eq_mul_sub D.hm M.x M.u M.hj
    M.hpos.ne' (M.hdir i hij)]
  refine mul_ne_zero (Complex.ofReal_ne_zero.mpr M.hpos.ne') (sub_ne_zero.mpr fun e => hih ?_)
  exact singletonLinePole_injOn_of_close D.hm M.x M.j M.hpos.ne' (D.alignedCrossings M.t M.P)
    M.hsep M.hclose w hi hh e.symm

end HeightIntervalChart.SingletonMove

namespace DatumGramContour
variable {F : Type} [Field F] [NumberField F] {a : ℕ} {d : Fin b → ℕ}
    {hd : ∑ i, (d i + 1) = a + 1} (C : DatumGramContour F a d hd) (hc : C.HasCorootChart)
    {X : Type*} [TopologicalSpace X] (g : Fin C.l → (Fin b → ℂ) → ℂ)

/-- Continuity of the translated sums on a set in a parameter space. -/
def HasContinuousBlockSumOn (p : X → Z) (A : Set X) : Prop :=
  ∀ f : Y → ℂ, ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f → ∀ y : Y,
    ContinuousOn (fun v => C.blockSum hc f g 0 (-y) (p v)) A

variable {C hc g} {p : X → Fin b → ℂ} {A : Set X}

/-- Continuity of all translated sums implies continuity of each coefficient
where the exponents are distinct. -/
theorem HasContinuousBlockSumOn.coefficient (H : C.HasContinuousBlockSumOn hc g p A)
    (hp : ContinuousOn p A) (hinj : ∀ v ∈ A, Function.Injective (p v)) (i : Fin C.l) :
    ContinuousOn (fun v => g i (p v)) A := by
  intro v hv
  obtain ⟨f, hf, hs, hn⟩ := C.exists_laplaceWeight_ne_zero i (p v)
  let c := fun k x => C.laplaceWeight f k (p x) * g k (p x)
  let t := fun k x => p x ∘ C.weylOrder hc k
  have hL : HasHeightShiftLimits (𝓝[A] v) Finset.univ t c := by
    intro y
    have h0 (s : Z) : heightShiftCharacter 0 s = 1 := by simp [heightShiftCharacter]
    refine ⟨_, (H f hf hs y v hv).tendsto.congr' (Eventually.of_forall fun w => ?_)⟩
    simp only [blockSum, weylHeightTest, h0, neg_neg, one_mul, t, c]
  have ht (k : Fin C.l) (_ : k ∈ Finset.univ) : Tendsto (t k) (𝓝[A] v) (𝓝 (t k v)) := by
    exact tendsto_pi_nhds.mpr fun _ => (tendsto_pi_nhds.mp (hp v hv).tendsto) _
  have hdif (k : Fin C.l) (_ : k ∈ Finset.univ) (hne : k ≠ i) : t i v ≠ t k v := by
    intro he
    apply hne.symm
    apply C.weylOrder_injective hc
    exact Equiv.ext fun r => hinj v hv (congrFun he r)
  obtain ⟨a, ha⟩ := hL.coefficient (t := fun k => t k v) ht (Finset.mem_univ i) hdif
  have he := tendsto_nhds_unique (ha.mono_left (pure_le_nhdsWithin hv)) (tendsto_pure_nhds _ _)
  subst a
  have hw := ((C.differentiable_laplaceWeight hf hs i).continuous.tendsto (p v)).comp (hp v hv).tendsto
  have h := ha.div hw hn
  rw [show c i v / C.laplaceWeight f i (p v) = g i (p v) from mul_div_cancel_left₀ _ hn] at h
  apply h.congr'
  filter_upwards [hw.eventually (eventually_ne_nhds hn)] with w hw'
  exact mul_div_cancel_left₀ _ hw'

variable [CompactSpace (AdeleQuotient F)] {S : ∀ i, CuspidalOperatorRealization F (d i)}
    {D : HeightIntervalChart b} {M : D.SingletonMove} {L : Fin D.k → PositiveRankCuspidalClass F}
    {h : Fin D.k} {B : HeightIntervalChart b} {x' : B.Centre} {hr : D.d M.j = D.d h}

theorem HasBlockStrip.continuous_sum_residue (H : C.HasBlockStrip hc M g) (hL : D.HasDatumLabels S L)
    (hlabel : ∀ p ∈ M.P, L p.1 = L p.2) (hh : h ∈ D.alignedCrossings M.t M.P)
    (hB : D.IsCrossingChart M.x M.hu hr M.c B x') {f : Y → ℂ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) (y z : Y) :
    Continuous (fun v => D.transverseResidue M.j h (C.blockSum hc f g y z) (B.planeParameter x' v)) := by
  obtain ⟨U, hU, hg, hneg, hclear⟩ := H
  obtain ⟨e, he⟩ := hB.2
  have hD := D.matchesRanks_of_labels S hL
  have hcancel := C.slotTerm_aligned_cancellation hc f g y z hD M.t M.P M.hor
    (fun p hp => hL.rank_eq (hlabel p hp)) (U := U) hneg (hclear f hf hs y z)
  obtain ⟨G, hdG, _, hv, _⟩ := (hg.stripBounds hc M.hu f y z).exists_regular
    hf hs hD M.offDiagonal hU hcancel
  obtain ⟨R, _, _, hR, _, hdisc⟩ := hg
  let p := B.planeParameter x'
  have hmem (v) : p v ∈ U ∧ D.restrictBlocks (p v) = p v := by
    let w := ((unitLineCoordinates M.u M.hu).symm (e v)).1
    let ζ := singletonLinePole D.hm M.x M.j M.c h w
    have hz : ζ.re ∈ Icc M.l M.r := by
      rw [show ζ.re = (singletonLinePole D.hm M.x M.j M.c h 0).re by simp only [ζ, singletonLinePole_re]]
      exact ⟨(M.hcross h hh).1.le, (M.hcross h hh).2.le⟩
    unfold p
    rw [← he v]
    refine ⟨?_, D.restrictBlocks_lineParameter _ _ _ _⟩
    change D.lineParameter M.x M.u w ζ ∈ U
    simpa only [HeightIntervalChart.perturbedLine, zero_smul, add_zero] using
      (hdisc w ζ hz 0 (mem_closedBall_self (by positivity))).1
  have hmem' (v) : p v ∈ D.restrictBlocks ⁻¹' U := by
    rw [mem_preimage, (hmem v).2]
    exact (hmem v).1
  have hne (v) : M.otherGaps h (p v) ≠ 0 := by
    unfold p
    rw [← he v]
    exact M.otherGaps_ne_zero hh (e v)
  have hp := B.continuous_planeParameter x'
  have hcG : Continuous (fun v => G (p v) / M.otherGaps h (p v)) :=
    (hdG.continuousOn.comp_continuous hp hmem').div ((M.continuous_otherGaps h).comp hp) hne
  refine hcG.congr fun v => Eq.symm ?_
  let w := ((unitLineCoordinates M.u M.hu).symm (e v)).1
  let ζ := singletonLinePole D.hm M.x M.j M.c h w
  let q := D.perturbedLine M.x M.u w ζ
  have ht : Tendsto q (𝓝[≠] 0) (𝓝 (p v)) := by
    unfold p
    rw [← he v]
    exact D.tendsto_perturbedLine M.x M.u w ζ
  have ho := hU.preimage D.differentiable_restrictBlocks.continuous
  have hlim := (hdG.continuousOn.continuousAt (ho.mem_nhds (hmem' v))).tendsto.comp ht
  have hlim' := ((M.continuous_otherGaps h).tendsto _).comp ht
  apply Tendsto.limUnder_eq
  apply (hlim.div hlim' (hne v)).congr'
  filter_upwards [ht.eventually (hU.mem_nhds (hmem v).1),
    D.eventually_alignedDenominator_ne M.t M.P M.offDiagonal M.x M.u w ζ,
    hlim'.eventually (eventually_ne_nhds (hne v))] with a ha hn hn'
  change G (q a) / M.otherGaps h (q a) = D.singletonGap M.j h (p v + a • D.blockDirection) *
    C.blockSum hc f g y z (p v + a • D.blockDirection)
  change M.otherGaps h (q a) ≠ 0 at hn'
  rw [show p v + a • D.blockDirection = q a by unfold p; rw [← he v]; rfl,
    hv _ ha (D.restrictBlocks_perturbed _ _ _ _ _) hn, ← C.blockSum_eq_sum_slotTerm hc f g y z,
    D.alignedPoleProduct_eq_gaps M.t M.P M.hj M.hfirst,
    ← Finset.mul_prod_erase _ _ hh, div_eq_iff hn']
  unfold HeightIntervalChart.SingletonMove.otherGaps
  ring

/-- Individual residues are continuous on the locus of distinct entries. -/
theorem HasBlockStrip.continuousOn_residue (H : C.HasBlockStrip hc M g) (hL : D.HasDatumLabels S L)
    (hlabel : ∀ p ∈ M.P, L p.1 = L p.2) (hh : h ∈ D.alignedCrossings M.t M.P)
    (hB : D.IsCrossingChart M.x M.hu hr M.c B x') (i : Fin C.l) :
    ContinuousOn (fun v => D.transverseResidue M.j h (g i) (B.planeParameter x' v))
      {v | Function.Injective (B.planeParameter x' v)} := by
  let G := fun i => D.transverseResidue M.j h (g i)
  suffices hC : C.HasContinuousBlockSumOn hc G (B.planeParameter x')
      {v | Function.Injective (B.planeParameter x' v)} from
    hC.coefficient (B.continuous_planeParameter x').continuousOn (fun _ hv => hv) i
  intro f hf hs y
  refine (H.continuous_sum_residue hL hlabel hh hB hf hs 0 (-y)).continuousOn.congr ?_
  intro v hv
  have hlim := H.profileGapLimits hL hlabel hh hB v
  refine Eq.trans ?_ ((hlim f hf hs).transverseResidue_eq hv 0 (-y)).symm
  exact Finset.sum_congr rfl fun k _ => congrArg (· * _) (hlim.weightedResidue_eq hv hf hs k).symm

/-- The collision locus has volume zero, so the separate residues are
almost everywhere strongly measurable on the entire shorter plane. -/
theorem HasBlockStrip.aestronglyMeasurable_residue (H : C.HasBlockStrip hc M g)
    (hL : D.HasDatumLabels S L) (hlabel : ∀ p ∈ M.P, L p.1 = L p.2)
    (hh : h ∈ D.alignedCrossings M.t M.P)
    (hB : D.IsCrossingChart M.x M.hu hr M.c B x') (i : Fin C.l) :
    AEStronglyMeasurable (fun v => D.transverseResidue M.j h (g i) (B.planeParameter x' v)) volume := by
  let A := {v | Function.Injective (B.planeParameter x' v)}
  have hA : ∀ᵐ v, v ∈ A := B.ae_injective_planeParameter x'
  have hm : NullMeasurableSet A volume :=
    MeasurableSet.univ.nullMeasurableSet.congr (ae_eq_univ.mpr hA).symm
  have hmeas := (H.continuousOn_residue hL hlabel hh hB i).aemeasurable₀ hm
  rw [Measure.restrict_eq_self_of_ae_mem hA] at hmeas
  exact hmeas.aestronglyMeasurable

end DatumGramContour
end Langlands.Global.GeneralLinearResidual
