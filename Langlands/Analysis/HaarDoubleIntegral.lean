import Langlands.Analysis.HaarConjugationOverlap
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Decay of double Haar integrals -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Set Topology Filter
open scoped Pointwise

namespace Langlands.Analysis

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  (μ : Measure H) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] [SFinite μ]

/-- Integrate a function along both left and inverse right translates in `C`. -/
def haarDoubleIntegral (C : Set H) (f : H → ℝ) (a : H) : ℝ :=
  ∫ u in C, ∫ x in C, f (x * a * u⁻¹) ∂μ ∂μ

omit [SecondCountableTopology H] [BorelSpace H] [MeasurableSpace H] in
lemma isCompact_haarConjugationOverlap {C : Set H} (hC : IsCompact C) (a z : H) :
    IsCompact (haarConjugationOverlap C a z) :=
  hC.inter_right (hC.isClosed.preimage (show Continuous (fun u => z * u * a⁻¹) by fun_prop))

omit [μ.IsMulRightInvariant] in
private lemma integrable_haarKernel {C : Set H} (hC : IsCompact C)
    {f : H → ℝ} (hf : Integrable f μ) (a : H) :
    Integrable (fun p : H × H => (haarConjugationOverlap C a p.2).indicator
      (fun _ => f p.2) p.1) ((μ.restrict C).prod μ) := by
  have : IsFiniteMeasure (μ.restrict C) := ⟨by simpa using hC.measure_lt_top (μ := μ)⟩
  let D := {p : H × H | p.1 ∈ C ∧ p.2 * p.1 * a⁻¹ ∈ C}
  have hD : IsClosed D := (hC.isClosed.preimage continuous_fst).inter
    (hC.isClosed.preimage (show Continuous (fun p : H × H => p.2 * p.1 * a⁻¹) by fun_prop))
  exact (hf.comp_snd _).indicator hD.measurableSet

/-- The density of the image of the product measure on `C × C` by
`(u,x) ↦ x * a * u⁻¹` is the measure of the overlap. -/
theorem haarDoubleIntegral_eq {C : Set H} (hC : IsCompact C) {f : H → ℝ}
    (hf : Integrable f μ) (a : H) :
    haarDoubleIntegral μ C f a = ∫ z, μ.real (haarConjugationOverlap C a z) * f z ∂μ ∧
    Integrable (fun z => μ.real (haarConjugationOverlap C a z) * f z) μ := by
  let F (u z : H) := (haarConjugationOverlap C a z).indicator (fun _ => f z) u
  have hF : Integrable (Function.uncurry F) ((μ.restrict C).prod μ) :=
    integrable_haarKernel μ hC hf a
  have he : (fun z => ∫ u in C, F u z ∂μ) =
      (fun z => μ.real (haarConjugationOverlap C a z) * f z) := by
    funext z
    have hs : haarConjugationOverlap C a z ⊆ C := fun _ h => h.1
    unfold F
    rw [setIntegral_indicator (isCompact_haarConjugationOverlap hC a z).measurableSet,
      inter_eq_self_of_subset_right hs, setIntegral_const, smul_eq_mul]
  refine ⟨?_, he ▸ hF.integral_prod_right⟩
  calc
    haarDoubleIntegral μ C f a = ∫ u in C, ∫ z, F u z ∂μ ∂μ := by
      refine setIntegral_congr_fun hC.measurableSet fun u hu => ?_
      rw [← integral_mul_right_eq_self (F u) (a * u⁻¹), ← integral_indicator hC.measurableSet]
      apply integral_congr_ae
      refine ae_of_all _ fun x => ?_
      have hx : u ∈ haarConjugationOverlap C a (x * (a * u⁻¹)) ↔ x ∈ C := by
        simp [haarConjugationOverlap, hu, ← mul_assoc]
      by_cases h : x ∈ C
      · simp only [F, indicator_of_mem h, indicator_of_mem (hx.mpr h), mul_assoc]
      · simp only [F, indicator_of_notMem h, indicator_of_notMem (mt hx.mp h)]
    _ = ∫ z, ∫ u in C, F u z ∂μ ∂μ := integral_integral_swap hF
    _ = _ := congrArg (fun g : H → ℝ => ∫ z, g z ∂μ) he

variable {ι : Type*} {w : ι → ℝ} {a : ι → H}

omit [SecondCountableTopology H] [SFinite μ] in
private theorem overlap_bound_mul (hw : ∀ t, 0 ≤ w t)
    (hb : ∀ C : Set H, IsCompact C → ∃ B : ℝ, 0 ≤ B ∧
      ∀ t z, w t * μ.real (haarConjugationOverlap C (a t) z) ≤ B)
    (k l : H) (C : Set H) (hC : IsCompact C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t z, w t * μ.real (haarConjugationOverlap C (k * a t * l) z) ≤ B := by
  let E := (fun x => x * l⁻¹) '' C ∪ (fun x => x * k) '' C
  have hE : IsCompact E := (hC.image (by fun_prop)).union (hC.image (by fun_prop))
  obtain ⟨B, hB, h⟩ := hb E hE
  refine ⟨B, hB, fun t z => le_trans (mul_le_mul_of_nonneg_left ?_ (hw t)) (h t z)⟩
  let S := haarConjugationOverlap E (a t) z
  have hs : haarConjugationOverlap C (k * a t * l) z ⊆ (fun u => u * l⁻¹) ⁻¹' S := by
    rintro u ⟨hu, hu'⟩
    exact ⟨Or.inl ⟨u, hu, rfl⟩, Or.inr ⟨_, hu', by group⟩⟩
  have he := measure_preimage_mul_right μ l⁻¹ S
  have hfin : μ ((fun u => u * l⁻¹) ⁻¹' S) ≠ ⊤ := by
    rw [he]
    exact (isCompact_haarConjugationOverlap hE _ _).measure_lt_top.ne
  exact (measureReal_mono hs hfin).trans_eq (congrArg ENNReal.toReal he)

omit [BorelSpace H] [SecondCountableTopology H] [SFinite μ] [μ.IsMulRightInvariant] in
private theorem eventually_empty_overlap {L : Filter ι} (hw : ∀ t, 0 ≤ w t)
    (ht : Tendsto w L atTop)
    (hb : ∀ C : Set H, IsCompact C → ∃ B : ℝ, 0 ≤ B ∧
      ∀ t z, w t * μ.real (haarConjugationOverlap C (a t) z) ≤ B)
    {C : Set H} (hC : IsCompact C) (hc : 0 < μ.real C) (z : H) :
    ∀ᶠ t in L, haarConjugationOverlap C (a t) z = ∅ := by
  let D := C⁻¹ * ({z} * C)
  have hD : IsCompact D := hC.inv.mul (isCompact_singleton.mul hC)
  let E := C ∪ ({z} * C) * D⁻¹
  have hE : IsCompact E := hC.union ((isCompact_singleton.mul hC).mul hD.inv)
  obtain ⟨B, -, h⟩ := hb E hE
  filter_upwards [(ht.atTop_mul_const hc).eventually (eventually_gt_atTop B)] with t hgt
  apply not_nonempty_iff_eq_empty.mp
  rintro ⟨u, hu, hu'⟩
  have ha : a t ∈ D := ⟨(z * u * (a t)⁻¹)⁻¹, inv_mem_inv.mpr hu', z * u,
    ⟨z, rfl, u, hu, rfl⟩, by group⟩
  have hs : C ⊆ haarConjugationOverlap E (a t) z := fun v hv =>
    ⟨Or.inl hv, Or.inr ⟨z * v, ⟨z, rfl, v, hv, rfl⟩, (a t)⁻¹, inv_mem_inv.mpr ha, rfl⟩⟩
  exact hgt.not_ge ((mul_le_mul_of_nonneg_left (measureReal_mono hs
    (isCompact_haarConjugationOverlap hE _ _).measure_lt_top.ne) (hw t)).trans (h t z))

/-- Uniform weighted overlap estimates on compact sets give little-oh decay
of the double integral, also after fixed translations on both sides. -/
theorem tendsto_haarDoubleIntegral_of_overlap {L : Filter ι} [L.IsCountablyGenerated]
    (hw : ∀ t, 0 ≤ w t) (ht : Tendsto w L atTop)
    (hb : ∀ C : Set H, IsCompact C → ∃ B : ℝ, 0 ≤ B ∧
      ∀ t z, w t * μ.real (haarConjugationOverlap C (a t) z) ≤ B)
    {C : Set H} (hC : IsCompact C) (hc : 0 < μ.real C) {f : H → ℝ} (hf : Integrable f μ)
    (k l : H) : Tendsto (fun t => w t * haarDoubleIntegral μ C f (k * a t * l)) L (𝓝 0) := by
  let g t := k * a t * l
  have hg := overlap_bound_mul μ hw hb k l
  obtain ⟨B, hB, h⟩ := hg C hC
  let F (t : ι) (z : H) := w t * (μ.real (haarConjugationOverlap C (g t) z) * f z)
  have he (t : ι) : w t * haarDoubleIntegral μ C f (g t) = ∫ z, F t z ∂μ := by
    rw [(haarDoubleIntegral_eq μ hC hf (g t)).1, ← integral_const_mul]
  change Tendsto (fun t => w t * haarDoubleIntegral μ C f (g t)) L _
  simp_rw [he]
  suffices Tendsto (fun t => ∫ z, F t z ∂μ) L (𝓝 (∫ _z : H, (0 : ℝ) ∂μ)) by simpa
  refine tendsto_integral_filter_of_dominated_convergence (F := F) (f := fun _ => 0)
    (fun z => B * ‖f z‖) (Eventually.of_forall fun t => ?_) (Eventually.of_forall fun t =>
      ae_of_all _ fun z => ?_) (hf.norm.const_mul B) (ae_of_all _ fun z => ?_)
  · exact ((haarDoubleIntegral_eq μ hC hf (g t)).2.const_mul (w t)).aestronglyMeasurable
  · unfold F
    rw [← mul_assoc, norm_mul, Real.norm_of_nonneg (mul_nonneg (hw t) measureReal_nonneg)]
    exact mul_le_mul_of_nonneg_right (h t z) (norm_nonneg _)
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_empty_overlap μ hw ht hg hC hc z] with t hzero
    simp [F, g, hzero]

end Langlands.Analysis
