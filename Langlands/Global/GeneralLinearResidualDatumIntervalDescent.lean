import Langlands.Global.GeneralLinearResidualDatumIntervalMove

/-! # From local interval moves to a centred expansion of the datum pairing -/
noncomputable section
open Filter Langlands.Analysis MeasureTheory NumberField
open Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Langlands.Global.GeneralLinearResidual
open CuspidalPairPoles (IsTrivialOnSplitCentre)
open CuspidalPairFunctionalEquation (HasIrreducibleAdmissibleComponents)

/-- A terminal list with one interval forces equality among all the
original labels, including when their ranks were not prescribed equal. -/
theorem eq_of_single_interval_list {α : Type*} {b : ℕ} (L : Fin b → α)
    {p : List (LabelledInterval α)} (hp : p ∈ intervalLists (intervalTailLabels L 0))
    (hk : p.length = 1) (i j : Fin b) : L i = L j := by
  obtain ⟨⟨n, c⟩, rfl⟩ := List.length_eq_one_iff.mp hk
  have he := mem_intervalLists.mp hp
  have hmem (k : Fin b) : L k ∈ intervalLabelMultiset [(n, c)] := by
    rw [he]
    simp [intervalTailLabels, List.mem_ofFn]
  have hall (k : Fin b) : L k = c := by
    apply Multiset.eq_of_mem_replicate (n := n + 1)
    simpa only [intervalLabelMultiset, add_zero] using hmem k
  exact (hall i).trans (hall j).symm

variable {F : Type} [Field F] [NumberField F] {a b : ℕ} {d : Fin b → ℕ}
    {hd : ∑ i, (d i + 1) = a + 1}
namespace DatumGramContour
variable (C : DatumGramContour F a d hd) (hc : C.HasCorootChart) (f : (Fin b → ℝ) → ℂ)
local notation "Y" => (Fin b → ℝ)
local notation "Z" => (Fin b → ℂ)

/-- Centred block sums on rank-compatible charts with exactly `k` intervals.
Different summands may use different assignments of the spectral slots. -/
def centredBlockSpan (k : ℕ) : Submodule ℂ (Y → Y → ℂ) :=
  Submodule.span ℂ {T | ∃ (D : HeightIntervalChart b) (g : Fin C.l → Z → ℂ),
    D.k = k ∧ D.MatchesRanks d ∧
    (∀ i, IsPolynomiallyBoundedCoefficient (fun v => g i (D.planeParameter 0 v))) ∧
    T = D.groupedEntry 0 (C.blockSum hc f g)}

variable {C hc f} {D : HeightIntervalChart b} {g : Fin C.l → (Fin b → ℂ) → ℂ}

theorem groupedEntry_mem_centredBlockSpan (hD : D.MatchesRanks d)
    (hg : ∀ i, IsPolynomiallyBoundedCoefficient (fun v => g i (D.planeParameter 0 v))) :
    D.groupedEntry 0 (C.blockSum hc f g) ∈ C.centredBlockSpan hc f D.k :=
  Submodule.subset_span ⟨D, g, rfl, hD, hg, rfl⟩

theorem centredBlockSpan_le {k : ℕ} {A : Prop} (hA : k = 1 → A)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) :
    C.centredBlockSpan hc f k ≤ intervalGramSpan b A := by
  apply Submodule.span_le.mpr
  rintro T ⟨D, g, hk, hD, hg, rfl⟩
  let K := fun i => C.weightedPlaneKernel i D f 0 (fun v => g i (D.planeParameter 0 v))
  refine D.groupedPlanePairing_zero_mem (fun h => hA (hk.symm.trans h)) Finset.univ
    (C.weylOrder hc) K ?_ (fun _ _ => Eventually.of_forall fun _ => rfl)
  intro i _
  obtain ⟨hm, M, N, hM, hb⟩ := hg i
  exact C.integrable_weightedPlaneKernel hf hs i D hD 0 hm.aestronglyMeasurable hM N hb

variable [CompactSpace (AdeleQuotient F)]

/-- Source labels include both the rank and the cuspidal isomorphism class. -/
def sourceLabels (S : ∀ i, CuspidalOperatorRealization F (d i)) (i : Fin b) : PositiveRankCuspidalClass F :=
  ⟨d i, (S i).isoClass⟩

/-- One entry for each stage and tail, with the local marked identities
and centred coefficient estimates at the last stage. -/
def HasIntervalDescent (C : DatumGramContour F a d hd) (hc : C.HasCorootChart)
    (S : ∀ i, CuspidalOperatorRealization F (d i)) (f : Y → ℂ) (v : Y → Y → ℂ) : Prop :=
  ∃ E : ℕ → List (LabelledInterval (PositiveRankCuspidalClass F)) → Y → Y → ℂ,
    E b [] = v ∧
    (∀ i : Fin b, HasIntervalStep (sourceLabels S i) (intervalTailLabels (sourceLabels S) (i.val + 1))
      (E (i.val + 1)) (E i)) ∧
    ∀ p ∈ intervalLists (intervalTailLabels (sourceLabels S) 0), E 0 p ∈ C.centredBlockSpan hc f p.length

theorem HasIntervalDescent.mem {S : ∀ i, CuspidalOperatorRealization F (d i)} {v : Y → Y → ℂ}
    (h : C.HasIntervalDescent hc S f v) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) :
    v ∈ intervalGramSpan b (HasCommonDatumClass F S) := by
  obtain ⟨E, hE, hstep, h0⟩ := h
  rw [← hE, intervalAverage_descent (sourceLabels S) E hstep]
  apply Submodule.sum_mem
  intro p hp
  apply Submodule.smul_mem
  have hcommon : p.length = 1 → HasCommonDatumClass F S :=
    fun hk => eq_of_single_interval_list (sourceLabels S) hp hk
  exact centredBlockSpan_le hcommon hf hs (h0 p hp)

end DatumGramContour

variable (F) [CompactSpace (AdeleQuotient F)]

/-- It suffices to construct the descent with coefficients agreeing almost
everywhere with the initial coefficients on arbitrarily regular planes. -/
theorem HasHigherDatumContourExpansion.of_intervalDescent
    (h : ∀ (b : ℕ) (d : Fin b → ℕ) (hd : ∑ i, (d i + 1) = a + 1)
      (S : ∀ i, CuspidalOperatorRealization F (d i)) (hb : 3 ≤ b),
      (∀ i, IsTrivialOnSplitCentre (S i)) → ∀ (Q : ∀ i, CuspidalSpectralPresentation.{0,0} (S i)),
      (∀ i, HasIrreducibleAdmissibleComponents (Q i)) →
      ∀ (φ : AdelicGL F (a + 1) → ℂ), IsCuspidalDatumSection d hd S φ →
      ∀ (f : (Fin b → ℝ) → ℂ), ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
      ∀ (C : DatumGramContour F a d hd) (hc : C.HasCorootChart) (R : ℝ),
        ∃ (u : DatumCentreSpace d) (g : Fin C.l → (Fin b → ℂ) → ℂ),
          C.RegularAt R (C.centreEquiv.symm u) ∧
          (∀ᵐ v, ∀ i, g i ((datumSingletonChart d (by omega)).planeParameter u v) =
            C.initialPlaneCoefficient φ u i v) ∧
          C.HasIntervalDescent hc S f ((datumSingletonChart d (by omega)).groupedEntry u (C.blockSum hc f g))) :
    HasHigherDatumContourExpansion F a := by
  apply HasHigherDatumContourExpansion.of_initialPlanes
  intro b d hd S hb hS Q hQ φ hφ f hf hs C hc R
  obtain ⟨u, g, hu, hg, hdesc⟩ := h b d hd S hb hS Q hQ φ hφ f hf hs C hc R
  refine ⟨u, hu, fun hi => ?_⟩
  have hpos : 0 < b := by omega
  have he : (datumSingletonChart d hpos).groupedEntry u (C.blockSum hc f g) =
      ∑ i, (datumSingletonChart d hpos).planeEntry u (C.weylOrder hc i) (C.initialPlaneKernel φ f u i) := by
    apply (datumSingletonChart d hpos).groupedPlanePairing_eq_sum Finset.univ u (C.weylOrder hc)
      (C.initialPlaneKernel φ f u) (fun i _ => hi i)
    intro y z
    filter_upwards [hg] with v hv
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hv i, C.initialPlaneKernel_weighted hpos]
    rfl
  rw [← he]
  exact hdesc.mem hf hs

end Langlands.Global.GeneralLinearResidual
