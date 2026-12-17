import Langlands.Global.GeneralLinearResidualDatumInversionContinuation

/-! # From an inversion continuation to the interval expansion -/
noncomputable section
open Langlands.Analysis MeasureTheory Set NumberField
open scoped NNReal
open Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Langlands.Global.GeneralLinearResidual
open CuspidalPairPoles (IsTrivialOnSplitCentre)
open CuspidalPairFunctionalEquation (HasIrreducibleAdmissibleComponents)
variable {F : Type} [Field F] [NumberField F] {a b : ℕ} {d : Fin b → ℕ}
    {hd : ∑ i, (d i + 1) = a + 1}
namespace DatumGramContour
variable {C : DatumGramContour F a d hd} {hc : C.HasCorootChart} {hb : 0 < b}
    {φ : AdelicGL F (a + 1) → ℂ}
    {g R : Fin C.l → (Fin b → ℂ) → ℂ} {f : (Fin b → ℝ) → ℂ} {α : Type*} {L : Fin b → α}
local notation "Z" => (Fin b → ℂ)
local notation "Y" => (Fin b → ℝ)

/-- On the imaginary plane all the clearing factors have modulus at least one. -/
theorem HasDominantBounds.imaginary_plane (H : C.HasDominantBounds g L) (hb : 0 < b)
    (i : Fin C.l) : IsPolynomiallyBoundedCoefficient
      (fun v => g i ((datumSingletonChart d hb).planeParameter 0 v)) := by
  let D := datumSingletonChart d hb
  let W : Set Z := {s | ∀ i, (s i).re = 0}
  have hw (s : Z) (hs : s ∈ W) : Antitone (fun j => (s j).re) ∧
      (∀ j, |(s j).re| ≤ 0) ∧ ∀ p ∈ dominantPairs L \ ∅, 1 ≤ ‖s p.1 - s p.2 - 1‖ := by
    refine ⟨fun j k _ => le_of_eq ((hs k).trans (hs j).symm), fun j => by simp [hs j], fun p _ => ?_⟩
    apply le_trans _ (Complex.abs_re_le_norm _)
    simp [hs p.1, hs p.2]
  obtain ⟨V, B, A, N, _, hV, hA, hdB, hB⟩ := H.cancel (Finset.empty_subset _) one_pos hw
  have heq (s) (h : s ∈ V) : g i s = B i s := by
    simpa [coordinateDifferenceProduct] using ((hdB i).2 s h (by simp [coordinateDifferenceProduct])).symm
  have hm (v) : D.planeParameter 0 v ∈ W := fun j => singleton_re hb 0 v j
  have hcont : Continuous (g i ∘ D.planeParameter 0) :=
    ((hdB i).1.congr heq).continuousOn.comp_continuous (D.continuous_planeParameter 0)
      (fun v => hV (hm v))
  refine ⟨hcont.measurable, A * (1 + ‖D.planeParameter 0 0‖) ^ N, N, by positivity, fun v => ?_⟩
  change ‖g i (D.planeParameter 0 v)‖ ≤ _
  rw [heq _ (hV (hm v)), mul_assoc, ← mul_pow]
  exact (hB _ (hm v) i).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (D.one_add_norm_planeParameter_le 0 v) N) hA)

theorem HasDominantBounds.zero_mem (H : C.HasDominantBounds g L) (hc : C.HasCorootChart)
    {P : Prop} (hb : 0 < b) (hp : b = 1 → P)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) :
    (datumSingletonChart d hb).groupedEntry 0 (C.blockSum hc f g) ∈ intervalGramSpan b P := by
  let D := datumSingletonChart d hb
  let K := fun i => C.weightedPlaneKernel i D f 0 (fun v => g i (D.planeParameter 0 v))
  refine D.groupedPlanePairing_zero_mem hp Finset.univ (C.weylOrder hc) K ?_
    (fun _ _ => Filter.Eventually.of_forall fun _ => rfl)
  intro i _
  obtain ⟨hm, M, N, hM, hN⟩ := H.imaginary_plane hb i
  exact C.integrable_weightedPlaneKernel hf hs i D (HeightIntervalChart.datumSingletonChart_matches d hb)
    0 hm.aestronglyMeasurable hM N hN

variable [CompactSpace (AdeleQuotient F)] {S : ∀ i, CuspidalOperatorRealization F (d i)}

/-- Start an ordered path with simultaneous agreement at large gaps. -/
theorem IsInversionContinuation.initialPath (H : C.IsInversionContinuation hc hb φ L g R)
    (hS : ∀ j, IsTrivialOnSplitCentre (S j)) (hφ : IsCuspidalDatumSection d hd S φ)
    (A η : ℝ) (hη : 0 < η) :
    ∃ (X : ℕ → DatumCentreSpace d) (c : ℝ≥0),
      (datumSingletonChart d hb).IsOrderedPath X A η ∧ 0 < c ∧
      C.Regular (C.centreEquiv.symm (X (b - 1))) ∧
      ∀ f : Y → ℂ, ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
        C.IntegrableInitialKernel φ f (X (b - 1)) ∧ C.averagedPairing hc φ f (X (b - 1)) =
          (c : ℂ) • (datumSingletonChart d hb).groupedEntry (X (b - 1)) (C.blockSum hc f g) := by
  obtain ⟨T, hT⟩ := C.exists_integrableInitialKernel hS hφ
  obtain ⟨B, hB⟩ := C.exists_gap_regularAt T
  obtain ⟨E, hE⟩ := H.2
  obtain ⟨X, hX⟩ := (datumSingletonChart d hb).exists_orderedPath (max A (max B E)) η hη
  let x : DatumCentreSpace d := X (b - 1)
  have hx (i j : Fin b) (hij : i < j) : max B E < x.val i - x.val j :=
    (le_max_right A _).trans_lt ((hX.1.1 (b - 1)).1.1 i j hij (by change i.val < b - 1; omega))
  obtain ⟨hr, hint⟩ := hT x (hB x fun i j hij => (le_max_left _ _).trans_lt (hx i j hij))
  obtain ⟨c, hc', he⟩ := C.exists_initialPlane_scale hb hc
  refine ⟨X, c, ⟨hX.1.mono (le_max_left _ _), hX.2⟩, hc', hr, fun f hf hs => ⟨hint hf hs, ?_⟩⟩
  obtain ⟨hi, hsum⟩ := he (hint hf hs)
  refine hsum.trans (congrArg ((c : ℂ) • ·) (Eq.symm ?_))
  apply (datumSingletonChart d hb).groupedPlanePairing_eq_sum Finset.univ x (C.weylOrder hc)
    (C.initialPlaneKernel φ f x) (fun i _ => hi i)
  intro y z
  filter_upwards with v
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hE x (fun j k hjk => (le_max_right _ _).trans_lt (hx j k hjk)) i v,
    C.initialPlaneKernel_weighted hb]
  rfl

variable (C hc hb S f g) in
/-- The total jump for the chosen continuation belongs to the interval span
on all sufficiently separated ordered paths with prescribed cluster size. -/
def HasIntervalJumps : Prop :=
  ∃ A η : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧ ∀ X : ℕ → DatumCentreSpace d,
    (datumSingletonChart d hb).IsOrderedPath X A η → ∀ v,
      C.IsPathResidueSum hc g (D := datumSingletonChart d hb) (sourceLabels S) X S f A η
        (show b - 1 < b by omega) v → v ∈ intervalGramSpan b (HasCommonDatumClass F S)

theorem HasIntervalJumps.of_injective (hc : C.HasCorootChart) (hb : 0 < b)
    (hinj : Function.Injective (sourceLabels S)) : C.HasIntervalJumps hc hb g f S := by
  refine ⟨0, 1 / 2, by norm_num, le_rfl, fun X _ v hv => ?_⟩
  rw [hv.eq_zero hinj]
  exact Submodule.zero_mem _

/-- For fixed data, the imaginary plane and the combined jumps account for
the entire initial pairing. -/
theorem IsInversionContinuation.expansion (H : C.IsInversionContinuation hc hb φ (sourceLabels S) g R)
    (hS : ∀ j, IsTrivialOnSplitCentre (S j)) (hφ : IsCuspidalDatumSection d hd S φ)
    (hb' : 1 < b) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f)
    (hJ : C.HasIntervalJumps hc hb g f S) :
    ∃ u : DatumCentreSpace d, C.Regular (C.centreEquiv.symm u) ∧ C.IntegrableInitialKernel φ f u ∧
      C.averagedPairing hc φ f u ∈ intervalGramSpan b (HasCommonDatumClass F S) := by
  obtain ⟨A, η, hη, hsmall, hj⟩ := hJ
  obtain ⟨X, c, hX, _, hr, hinit⟩ := H.initialPath hS hφ A η hη
  obtain ⟨hint, he⟩ := hinit f hf hs
  refine ⟨X (b - 1), hr, hint, ?_⟩
  rw [he]
  apply Submodule.smul_mem
  have hd := hasDominantBounds_iff.mpr ⟨_, H.1.complete⟩
  apply (Submodule.sub_mem_iff_left _ (hd.zero_mem hc hb (by omega) hf hs)).mp
  exact hj X hX _ (hd.path hc hb hX hsmall hf hs (show b - 1 < b by omega))

end DatumGramContour

variable (F) [CompactSpace (AdeleQuotient F)]

/-- Product expansions on initial planes and a jump calculation for repeated
labels suffice for the higher datum contour expansion. -/
theorem HasHigherDatumContourExpansion.of_initialInversionProducts
    (h : ∀ (b : ℕ) (d : Fin b → ℕ) (hd : ∑ i, (d i + 1) = a + 1)
      (S : ∀ i, CuspidalOperatorRealization F (d i)) (hb : 3 ≤ b),
      (∀ i, IsTrivialOnSplitCentre (S i)) → ∀ (Q : ∀ i, CuspidalSpectralPresentation.{0,0} (S i)),
      (∀ i, HasIrreducibleAdmissibleComponents (Q i)) →
      ∀ (φ : AdelicGL F (a + 1) → ℂ), IsCuspidalDatumSection d hd S φ →
      ∀ (C : DatumGramContour F a d hd) (hc : C.HasCorootChart),
        C.HasInitialInversionProducts hc (by omega) φ (DatumGramContour.sourceLabels S) ∧
        (¬ Function.Injective (DatumGramContour.sourceLabels S) →
          ∀ g R, C.IsInversionContinuation hc (by omega) φ (DatumGramContour.sourceLabels S) g R →
          ∀ (f : (Fin b → ℝ) → ℂ), ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
            C.HasIntervalJumps hc (by omega) g f S)) :
    HasHigherDatumContourExpansion F a := by
  intro b d hd S hb hS Q hQ φ hφ f hf hs C hc
  obtain ⟨hP, hJ⟩ := h b d hd S hb hS Q hQ φ hφ C hc
  obtain ⟨g, R, H⟩ := hP.continue
  refine H.expansion hS hφ (by omega) hf hs ?_
  by_cases hinj : Function.Injective (DatumGramContour.sourceLabels S)
  · exact DatumGramContour.HasIntervalJumps.of_injective hc _ hinj
  exact hJ hinj _ _ H f hf hs

end Langlands.Global.GeneralLinearResidual
