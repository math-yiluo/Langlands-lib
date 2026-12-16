import Langlands.Global.GeneralLinearResidualDatumResidueDenominator

/-! # Polynomial bounds and integrability of individual singleton residues -/
noncomputable section
open Filter Langlands.Analysis MeasureTheory Set Submodule NumberField Metric
open scoped Topology
open Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Langlands.Global.GeneralLinearResidual.DatumGramContour
variable {F : Type} [Field F] [NumberField F] {a b : ℕ} {d : Fin b → ℕ}
    {hd : ∑ i, (d i + 1) = a + 1} (C : DatumGramContour F a d hd)
    {hc : C.HasCorootChart} {D : HeightIntervalChart b} (M : D.SingletonMove)
    (h : Fin D.k) (B : HeightIntervalChart b) (x' : B.Centre)
    (g : Fin C.l → (Fin b → ℂ) → ℂ)

/-- Unweighted transverse coefficient in the coordinates of the shorter plane. -/
def residueCoefficient (i : Fin C.l) (v : IntervalCentreEuclideanSpace B.m B.d) : ℂ :=
  D.transverseResidue M.j h (g i) (B.planeParameter x' v)

variable {C M h B x' g} {hr : D.d M.j = D.d h}

/-- The coefficient bound after clearing the denominator passes to the
residue after clearing all factors except the crossed gap. -/
theorem HasClearedDiscGrowth.residue_bound {U : Set (Fin b → ℂ)}
    (hg : C.HasClearedDiscGrowth g M.x M.u M.l M.r M.t M.P U)
    (hh : h ∈ D.alignedCrossings M.t M.P) (hB : D.IsCrossingChart M.x M.hu hr M.c B x')
    (hlim : ∀ v, C.HasProfileGapLimits hc D M.j h g (B.planeParameter x' v)) :
    ∃ (A : ℝ) (N : ℕ), 0 ≤ A ∧ ∀ i v, Function.Injective (B.planeParameter x' v) →
      ‖M.remainingDenominator h (B.planeParameter x' v) * C.residueCoefficient M h B x' g i v‖ ≤
        A * (1 + ‖B.planeParameter x' v‖) ^ N := by
  obtain ⟨R, A, N, hR, hA, hdisc⟩ := hg
  obtain ⟨e, he⟩ := hB.2
  have hcard : 0 < (D.alignedPairs M.t M.P 1).card := Finset.card_pos.mpr ⟨_, M.gapPair_mem hh⟩
  have hball : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∈ closedBall 0 ((D.alignedPairs M.t M.P 1).card * R) :=
    (nhdsWithin_le_nhds (closedBall_mem_nhds _ (by positivity)))
  refine ⟨A, N, hA, fun i v hv => ?_⟩
  let w := ((unitLineCoordinates M.u M.hu).symm (e v)).1
  let ζ := singletonLinePole D.hm M.x M.j M.c h w
  have hz : ζ.re ∈ Icc M.l M.r := by
    rw [show ζ.re = (singletonLinePole D.hm M.x M.j M.c h 0).re by simp only [ζ, singletonLinePole_re]]
    exact ⟨(M.hcross h hh).1.le, (M.hcross h hh).2.le⟩
  let p := D.perturbedLine M.x M.u w ζ
  have hp : Tendsto p (𝓝[≠] 0) (𝓝 (B.planeParameter x' v)) := by
    rw [← he v]
    exact D.tendsto_perturbedLine M.x M.u w ζ
  have hres : Tendsto (fun z => D.singletonGap M.j h (p z) * g i (p z)) (𝓝[≠] 0)
      (𝓝 (C.residueCoefficient M h B x' g i v)) := by
    have ht := (hlim v).tendsto_coefficient hv i
    rw [← he v] at ht
    unfold residueCoefficient
    rw [← he v]
    exact ht
  have hl := ((((M.continuous_remainingDenominator h).tendsto _).comp hp).mul hres).norm
  have hu : Tendsto (fun z => A * (1 + ‖p z‖) ^ N) (𝓝[≠] 0)
      (𝓝 (A * (1 + ‖B.planeParameter x' v‖) ^ N)) :=
    tendsto_const_nhds.mul ((tendsto_const_nhds.add hp.norm).pow N)
  apply le_of_tendsto_of_tendsto hl hu
  filter_upwards [hball, D.eventually_alignedDenominator_ne M.t M.P M.offDiagonal M.x M.u w ζ]
    with a ha hn
  have hbd := (hdisc w ζ hz a ha).2 hn i
  change ‖M.remainingDenominator h (p a) * (D.singletonGap M.j h (p a) * g i (p a))‖ ≤ _
  rw [mul_left_comm, ← mul_assoc, ← M.denominator_eq hh]
  exact hbd

variable [CompactSpace (AdeleQuotient F)] {S : ∀ i, CuspidalOperatorRealization F (d i)}
    {L : Fin D.k → PositiveRankCuspidalClass F} {f : (Fin b → ℝ) → ℂ}

/-- On a plane with distinct real slots each unweighted residue is a
measurable polynomially bounded coefficient. -/
theorem HasBlockStrip.polynomiallyBounded_residue (H : C.HasBlockStrip hc M g)
    (hL : D.HasDatumLabels S L) (hlabel : ∀ p ∈ M.P, L p.1 = L p.2)
    (hh : h ∈ D.alignedCrossings M.t M.P) (hB : D.IsCrossingChart M.x M.hu hr M.c B x')
    (hx : Function.Injective (B.planeParameter x' 0)) (i : Fin C.l) :
    IsPolynomiallyBoundedCoefficient (C.residueCoefficient M h B x' g i) := by
  have hinj := B.injective_planeParameter_of_zero hx
  have hcont : Continuous (C.residueCoefficient M h B x' g i) := by
    apply continuousOn_univ.mp
    exact (H.continuousOn_residue hL hlabel hh hB i).mono fun v _ => hinj v
  obtain ⟨δ, hδ, hlow⟩ := M.exists_remaining_lower hh hB hx
  obtain ⟨A, N, hA, hbound⟩ := H.choose_spec.2.1.residue_bound hh hB (H.profileGapLimits hL hlabel hh hB)
  let K := 1 + ‖B.planeParameter x' 0‖
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨hcont.measurable, A * K ^ N / δ, N, by positivity, fun v => ?_⟩
  have ht := hbound i v (hinj v)
  rw [norm_mul] at ht
  rw [div_mul_eq_mul_div, le_div_iff₀ hδ, mul_comm _ δ]
  calc
    _ ≤ _ := (mul_le_mul_of_nonneg_right (hlow v) (norm_nonneg _)).trans ht
    _ ≤ A * (K * (1 + ‖v‖)) ^ N := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (B.one_add_norm_planeParameter_le x' v) N) hA
    _ = _ := by rw [mul_pow, mul_assoc]

/-- With both Laplace factors restored the residue kernels are integrable. -/
theorem HasBlockStrip.integrable_weightedResidue (H : C.HasBlockStrip hc M g)
    (hL : D.HasDatumLabels S L) (hlabel : ∀ p ∈ M.P, L p.1 = L p.2)
    (hh : h ∈ D.alignedCrossings M.t M.P) (hB : D.IsCrossingChart M.x M.hu hr M.c B x')
    (hx : Function.Injective (B.planeParameter x' 0)) (hD : B.MatchesRanks d)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) (i : Fin C.l) :
    Integrable (C.weightedPlaneKernel i B f x' (C.residueCoefficient M h B x' g i)) := by
  obtain ⟨hm, A, N, hA, ha⟩ := H.polynomiallyBounded_residue hL hlabel hh hB hx i
  exact C.integrable_weightedPlaneKernel hf hs i B hD x' hm.aestronglyMeasurable hA N ha

/-- The grouped residue can therefore be integrated one Weyl term at a time. -/
theorem HasBlockStrip.groupedEntry_residue_eq_sum (H : C.HasBlockStrip hc M g)
    (hL : D.HasDatumLabels S L) (hlabel : ∀ p ∈ M.P, L p.1 = L p.2)
    (hh : h ∈ D.alignedCrossings M.t M.P) (hB : D.IsCrossingChart M.x M.hu hr M.c B x')
    (hx : Function.Injective (B.planeParameter x' 0)) (hD : B.MatchesRanks d)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) :
    B.groupedEntry x' (fun y z => D.transverseResidue M.j h (C.blockSum hc f g y z)) =
      ∑ i, B.planeEntry x' (C.weylOrder hc i)
        (C.weightedPlaneKernel i B f x' (C.residueCoefficient M h B x' g i)) := by
  rw [groupedEntry_residue_blockSum B x' (Eventually.of_forall (H.profileGapLimits hL hlabel hh hB)) hf hs]
  exact B.groupedPlanePairing_eq_sum Finset.univ x' (C.weylOrder hc) _
    (fun i _ => H.integrable_weightedResidue hL hlabel hh hB hx hD hf hs i)
    (fun _ _ => Eventually.of_forall fun _ => rfl)

end Langlands.Global.GeneralLinearResidual.DatumGramContour
