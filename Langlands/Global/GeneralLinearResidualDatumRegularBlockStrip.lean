import Langlands.Global.GeneralLinearResidualDatumBlockShift

/-! # Moving the grouped block sum across locally regular strips -/
noncomputable section
open Filter Langlands.Analysis MeasureTheory Set Submodule NumberField
open scoped Topology
open Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace Langlands.Global.GeneralLinearResidual.DatumGramContour
variable {F : Type} [Field F] [NumberField F] {a b : ℕ} {d : Fin b → ℕ}
    {hd : ∑ i, (d i + 1) = a + 1} (C : DatumGramContour F a d hd) (hc : C.HasCorootChart)
    {D : HeightIntervalChart b} (g : Fin C.l → (Fin b → ℂ) → ℂ) (x : D.Centre)
    (u : IntervalCentreEuclideanSpace D.m D.d)
local notation "Y" => (Fin b → ℝ)
local notation "Z" => (Fin b → ℂ)
local notation "eD" => intervalCentreEuclideanEquiv D.m D.d D.hm

/-- The same analytic estimates as for a crossing strip, with every aligned
pole order zero. The direction may move several intervals simultaneously. -/
def HasRegularBlockStrip (l r : ℝ) : Prop :=
  ∃ (t : Fin D.k → ℤ) (P : Finset (Fin D.k × Fin D.k)) (U : Set Z),
    (∀ p ∈ P, p.swap ∉ P) ∧ (∀ p ∈ P, D.d p.1 = D.d p.2) ∧
    (∀ p ∈ P, D.alignedPoleOrder t p = 0) ∧ IsOpen U ∧ C.HasClearedDiscGrowth g x u l r t P U ∧
    (∀ p ∈ D.alignedPairs t P 0, ∀ s ∈ U, s p.1 = s p.2 → D.alignedDenominator t P s ≠ 0 →
      ∀ w ∈ C.weylSlots hc, g (C.indexOfSlot hc (w * Equiv.swap p.1 p.2)) s = -g (C.indexOfSlot hc w) s) ∧
    ∀ f : Y → ℂ, ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
      ∀ y z, ∃ H : Z → ℂ, DifferentiableOn ℂ H U ∧ ∀ s ∈ U,
        D.alignedDenominator t P s ≠ 0 → H s = D.alignedDenominator t P s * C.blockSum hc f g y z s

/-- The translated Gram entry at a real displacement along the line. -/
def blockEntryAt (f : Y → ℂ) (r : ℝ) : Y → Y → ℂ :=
  D.groupedEntry (x + r • (eD).symm u) (C.blockSum hc f g)

variable {C hc g x u} {l r l' r' : ℝ} {f : (Fin b → ℝ) → ℂ}

/-- When each coefficient is already holomorphic, one can take an empty
collection of aligned pairs and work with bounds on the strip itself. -/
theorem HasRegularBlockStrip.of_holomorphic {U : Set (Fin b → ℂ)}
    (hU : IsOpen U) (hdg : ∀ i, DifferentiableOn ℂ (g i) U)
    {A : ℝ} (hA : 0 ≤ A) (N : ℕ)
    (hg : ∀ (w : (ℝ ∙ u)ᗮ) (ζ : ℂ), ζ.re ∈ Icc l r →
      let s := D.lineParameter x u w ζ
      s ∈ U ∧ ∀ i, ‖g i s‖ ≤ A * (1 + ‖s‖) ^ N) :
    C.HasRegularBlockStrip hc g x u l r := by
  have he (n : ℤ) : D.alignedPairs 0 ∅ n = ∅ := by simp [HeightIntervalChart.alignedPairs]
  have hone (s : Z) : D.alignedDenominator 0 ∅ s = 1 := by
    simp [HeightIntervalChart.alignedDenominator, he, coordinateDifferenceProduct]
  refine ⟨0, ∅, U, by simp, by simp, by simp, hU, ⟨1, A, N, one_pos, hA, ?_⟩,
    by simp [he], ?_⟩
  · intro w ζ hz z hmem
    have hz' : z = 0 := by simpa [he] using hmem
    subst z
    simpa only [HeightIntervalChart.perturbedLine, zero_smul, add_zero, hone, ne_eq, one_ne_zero, not_false_eq_true,
      one_mul, true_implies] using hg w ζ hz
  · intro f hf hs y z
    refine ⟨C.blockSum hc f g y z, ?_, fun s _ _ => by rw [hone, one_mul]⟩
    unfold blockSum
    exact DifferentiableOn.fun_sum fun i _ =>
      (((C.differentiable_laplaceWeight hf hs i).differentiableOn).mul (hdg i)).mul
        (weylHeightTest_differentiable (C.weylOrder hc i) y z).differentiableOn

theorem HasRegularBlockStrip.mono (H : C.HasRegularBlockStrip hc g x u l r)
    (hl : l ≤ l') (hr : r' ≤ r) : C.HasRegularBlockStrip hc g x u l' r' := by
  obtain ⟨t, P, U, hor, hrank, ho, hU, ⟨R, A, N, hR, hA, hg⟩, hneg, hclear⟩ := H
  exact ⟨t, P, U, hor, hrank, ho, hU, ⟨R, A, N, hR, hA, fun w ζ hz =>
    hg w ζ ⟨hl.trans hz.1, hz.2.trans hr⟩⟩, hneg, hclear⟩

theorem HasRegularBlockStrip.entry_eq (H : C.HasRegularBlockStrip hc g x u l r)
    (hD : D.MatchesRanks d) (hu : ‖u‖ = 1) (hlr : l ≤ r)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) :
    C.blockEntryAt hc g x u f r = C.blockEntryAt hc g x u f l := by
  obtain ⟨t, P, U, hor, hrank, ho, hU, hg, hneg, hclear⟩ := H
  have hp : ∀ p ∈ P, p.1 ≠ p.2 := by
    rintro ⟨i,k⟩ hik (he : i = k)
    subst k
    exact hor _ hik hik
  funext y z
  have hcancel := C.slotTerm_aligned_cancellation hc f g y z hD t P hor hrank
    (U := U) hneg (hclear f hf hs y z)
  have he := (hg.stripBounds hc hu f y z).integral_eq hf hs hD hp hU hcancel ho hlr
  unfold blockEntryAt HeightIntervalChart.groupedEntry groupedPlanePairing
  simp_rw [C.blockSum_eq_sum_slotTerm hc f g y z]
  exact congrArg (starRingEnd ℂ) he

theorem HasRegularBlockStrip.eqOn (H : C.HasRegularBlockStrip hc g x u l r)
    (hD : D.MatchesRanks d) (hu : ‖u‖ = 1) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f)
    (hl : l' ∈ Icc l r) (hr : r' ∈ Icc l r) :
    C.blockEntryAt hc g x u f r' = C.blockEntryAt hc g x u f l' :=
  ((H.mono le_rfl hr.2).entry_eq hD hu hr.1 hf hs).trans
    ((H.mono le_rfl hl.2).entry_eq hD hu hl.1 hf hs).symm

/-- The integer alignments and the open sets for clearing poles can vary
from one neighbourhood of the displacement to the next. -/
theorem blockEntryAt_eq_of_locally_regular (hD : D.MatchesRanks d) (hu : ‖u‖ = 1)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) (hlr : l ≤ r)
    (H : ∀ a ∈ Icc l r, ∃ l' r', a ∈ Ioo l' r' ∧ C.HasRegularBlockStrip hc g x u l' r') :
    C.blockEntryAt hc g x u f r = C.blockEntryAt hc g x u f l := by
  let T := fun a : Icc l r => C.blockEntryAt hc g x u f a
  have hloc : IsLocallyConstant T := by
    refine (IsLocallyConstant.iff_eventually_eq T).mpr fun a => ?_
    obtain ⟨l', r', ha, hstrip⟩ := H a a.property
    filter_upwards [continuous_subtype_val.continuousAt.eventually
      (isOpen_Ioo.mem_nhds ha)] with t ht
    exact hstrip.eqOn hD hu hf hs (Ioo_subset_Icc_self ha) (Ioo_subset_Icc_self ht)
  have : PreconnectedSpace (Icc l r) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  exact hloc.apply_eq_of_preconnectedSpace ⟨r, right_mem_Icc.mpr hlr⟩ ⟨l, left_mem_Icc.mpr hlr⟩

end Langlands.Global.GeneralLinearResidual.DatumGramContour
