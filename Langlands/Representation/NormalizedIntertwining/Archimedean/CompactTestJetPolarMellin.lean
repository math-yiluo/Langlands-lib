import Langlands.Analysis.Meromorphic.CompactTestJetSlice
import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexPolarAmplitudeMellin

/-! # The complex rank-one Mellin numerator in finite test jets -/

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ContDiff

namespace Langlands.NormalizedIntertwining.Archimedean.ComplexRankOne

open Langlands.TruncatedMellin (denominator endpointNumerator_eq_smul_mellin)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

omit [CompleteSpace E] in
private theorem integrableOn_mellinWeight_smul {f : ℝ → E} (hf : ContinuousOn f (Icc 0 1))
    {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) • f t) (Ioc 0 1) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hw : IntegrableOn (fun t : ℝ => t ^ (s.re - 1)) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  have hc : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (s - 1)) (Ioc 0 1) :=
    Complex.continuous_ofReal.continuousOn.cpow_const fun t ht =>
      Complex.ofReal_mem_slitPlane.mpr ht.1
  refine (hw.mul_const C).mono'
    ((hc.smul (hf.mono Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_Ioc) ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
  rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht.1, Complex.sub_re, Complex.one_re]
  exact mul_le_mul_of_nonneg_left (hC t (Ioc_subset_Icc_self ht)) (Real.rpow_nonneg ht.1.le _)

private theorem map_mellin_indicator (e : E →L[ℂ] F) {f : ℝ → E}
    (hf : ContinuousOn f (Icc 0 1)) {s : ℂ} (hs : 0 < s.re) :
    e (mellin ((Ioc 0 1).indicator f) s) =
      mellin ((Ioc 0 1).indicator (e ∘ f)) s := by
  simp_rw [mellin, ← Set.indicator_smul, integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict_of_subset Ioc_subset_Ioi_self]
  rw [← e.integral_comp_comm (integrableOn_mellinWeight_smul hf hs)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun t => e.map_smul _ _)

/-- In the convergence half-plane, a continuous linear image of the
polar numerator agrees with the cleared integral of the projected kernel. -/
theorem HasPolarAmplitude.linearMap_numerator_eq_smul_integral (N : ℕ)
    (e : E →L[ℂ] F) {f : ℂ → F} {B : ℝ × ℝ → E} {u : ℂ}
    (h : HasPolarAmplitude f (e ∘ B) u) (hf : Continuous f) (hB : Continuous B)
    (hS : ContDiffOn ℝ ∞ B (Ioo (-1 : ℝ) 1 ×ˢ (univ : Set ℝ))) (hu : 0 < u.re) :
    Integrable f ∧ e (polarAmplitudeNumerator N B u) =
      denominator (N + 1) (2 * u) • ∫ z, f z := by
  have hi := h.integrable hf (e.continuous.comp hB) hu
  have hC := continuous_polarAmplitudeAverage hB
  have hsub : Icc (0 : ℝ) (1 / 2) ⊆ Ioo (-1 : ℝ) 1 :=
    fun _ ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hhol := ((contDiffOn_polarAmplitudeAverage hS).mono hsub).of_le
    (show (↑N + 1 : ℕ∞ω) ≤ ∞ by simp)
  have hs : 0 < (2 * u).re := by simpa using hu
  have hAvg : e ∘ polarAmplitudeAverage B = polarAmplitudeAverage (e ∘ B) := by
    funext t
    have hc : Continuous (fun θ : ℝ => B (t, θ)) :=
      hB.comp (continuous_const.prodMk continuous_id)
    have hint : IntegrableOn (fun θ : ℝ => B (t, θ)) (Ioo (-Real.pi) Real.pi) :=
      (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    exact (e.integral_comp_comm hint).symm
  refine ⟨hi, ?_⟩
  rw [polarAmplitudeNumerator, endpointNumerator_eq_smul_mellin N hhol hC.continuousOn hs,
    map_smul, map_mellin_indicator e hC.continuousOn hs, hAvg, ← h.integral_eq_mellin hf hi]

open Langlands.Analysis (compactTestJetSpace compactTestJet compactTestJetSlice compactTestJetEval
  compactTestJetEval_apply contDiffOn_compactTestJetSlice isClosed_compactTestJetSpace)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Take the finite right jet of every polar amplitude slice. -/
def compactTestJetPolarAmplitude (K : Compacts V) (q : ℕ) {A : (ℝ × ℝ) × V → ℂ}
    (hA : ∀ p : ℝ × ℝ, ContDiff ℝ ∞ (fun y => A (p, y)))
    (hK : ∀ p : ℝ × ℝ, EqOn (fun y => A (p, y)) 0 (K : Set V)ᶜ) :
    ℝ × ℝ → compactTestJetSpace (F := ℂ) K q :=
  fun p => compactTestJet K q ⟨fun y => A (p, y), (hA p).of_le (by simp), hK p⟩

/-- The complex polar numerator with its right variable in a fixed compact test jet space. -/
def compactTestJetPolarNumerator (K : Compacts V) (q N : ℕ) {A : (ℝ × ℝ) × V → ℂ}
    (hA : ∀ p : ℝ × ℝ, ContDiff ℝ ∞ (fun y => A (p, y)))
    (hK : ∀ p : ℝ × ℝ, EqOn (fun y => A (p, y)) 0 (K : Set V)ᶜ) :
    ℂ → compactTestJetSpace (F := ℂ) K q :=
  polarAmplitudeNumerator N (compactTestJetPolarAmplitude K q hA hK)

/-- Joint smoothness on the open radial strip and continuity in the jet norm
give a holomorphic numerator. Point evaluation recovers the cleared scalar
kernel integral in the convergence half-plane. -/
theorem compactTestJetPolarNumerator_spec (K : Compacts V) (q N : ℕ)
    {A : (ℝ × ℝ) × V → ℂ}
    (hA : ∀ p : ℝ × ℝ, ContDiff ℝ ∞ (fun y => A (p, y)))
    (hK : ∀ p : ℝ × ℝ, EqOn (fun y => A (p, y)) 0 (K : Set V)ᶜ)
    (hB : Continuous (compactTestJetPolarAmplitude K q hA hK))
    (hS : ContDiffOn ℝ ∞ A ((Ioo (-1 : ℝ) 1 ×ˢ (univ : Set ℝ)) ×ˢ univ))
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z] {u : Z → ℂ}
    (hu : Differentiable ℂ u) {G : Z → ℂ × V → ℂ}
    (hG : ∀ ν, 0 < (u ν).re → ∀ y, Continuous (fun z => G ν (z, y)))
    (hAmp : ∀ ν, 0 < (u ν).re → ∀ y,
      HasPolarAmplitude (fun z => G ν (z, y)) (fun p => A (p, y)) (u ν)) :
    DifferentiableOn ℂ (fun ν => compactTestJetPolarNumerator K q N hA hK (u ν))
        {ν | -((N + 1 : ℕ) : ℝ) < (2 * u ν).re} ∧
      ∀ ν, 0 < (u ν).re → ∀ y,
        Integrable (fun z : ℂ => G ν (z, y)) ∧
          compactTestJetEval K q y (compactTestJetPolarNumerator K q N hA hK (u ν)) =
            denominator (N + 1) (2 * u ν) • ∫ z, G ν (z, y) := by
  let J := compactTestJetSpace (F := ℂ) K q
  let B : ℝ × ℝ → J := compactTestJetPolarAmplitude K q hA hK
  have hComplete : CompleteSpace J :=
    (isClosed_compactTestJetSpace (F := ℂ) K q).isComplete.completeSpace_coe
  have hBS : ContDiffOn ℝ ∞ B (Ioo (-1 : ℝ) 1 ×ˢ (univ : Set ℝ)) := by
    apply (contDiffOn_compactTestJetSlice K q (isOpen_Ioo.prod isOpen_univ) hS
      (fun p _ => hK p)).congr
    intro p hp
    simp only [B, compactTestJetPolarAmplitude, compactTestJetSlice, dite_eq_left hp]
  refine ⟨(differentiableOn_polarAmplitudeNumerator N hB hBS).comp hu.differentiableOn
    (fun _ h => h), fun ν hν y => ?_⟩
  let e : J →L[ℂ] ℂ := compactTestJetEval K q y
  have he : e ∘ B = fun p => A (p, y) := by
    funext p
    exact compactTestJetEval_apply K q _ y
  have hp : HasPolarAmplitude (fun z => G ν (z, y)) (e ∘ B) (u ν) := he ▸ hAmp ν hν y
  exact @HasPolarAmplitude.linearMap_numerator_eq_smul_integral J ℂ _ _ hComplete _ _ _
    N e _ B _ hp (hG ν hν y) hB hBS hν

end Langlands.NormalizedIntertwining.Archimedean.ComplexRankOne
