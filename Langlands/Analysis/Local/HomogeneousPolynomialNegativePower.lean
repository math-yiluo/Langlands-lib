import Langlands.Analysis.Local.HomogeneousPolynomialLine
import Langlands.Analysis.Local.PolynomialNegativePower
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Algebra.MvPolynomial

/-! # Locally integrable negative powers of homogeneous polynomials -/

noncomputable section

namespace Langlands.Analysis

open Filter MeasureTheory Metric Set _root_.Topology
open scoped ENNReal

universe u w

variable {F : Type u} [NontriviallyNormedField F] [IsUltrametricDist F] [ProperSpace F]
  [MeasurableSpace F] [BorelSpace F]
  {ι : Type w} [Fintype ι] [MeasurableSpace (ι → F)] [BorelSpace (ι → F)]

private theorem lintegral_lt_top_of_uniform_line_bound
    (μ : Measure (ι → F)) [μ.IsAddHaarMeasure] (μF : Measure F) [μF.IsAddHaarMeasure]
    (g : (ι → F) → ℝ≥0∞) (hg : Measurable g) (v : ι → F) (M : ℝ≥0∞) (hM : M < ∞)
    (hLine : ∀ x : ι → F, (∫⁻ t in closedBall (0 : F) 1, g (x + t • v) ∂μF) ≤ M)
    (K : Set (ι → F)) (hK : IsCompact K) : (∫⁻ x in K, g x ∂μ) < ∞ := by
  let I := closedBall (0 : F) 1
  have hI : IsCompact I := isCompact_closedBall _ _
  have hIo : IsOpen I := IsUltrametricDist.isOpen_closedBall _ one_ne_zero
  have hInz : μF I ≠ 0 := hIo.measure_ne_zero μF ⟨0, mem_closedBall_self zero_le_one⟩
  let K' := (fun z : (ι → F) × F => z.1 - z.2 • v) '' (K ×ˢ I)
  have hK' : IsCompact K' := (hK.prod hI).image (continuous_fst.sub (continuous_snd.smul continuous_const))
  have hFin : IsFiniteMeasure (μ.restrict K') := isFiniteMeasure_restrict.mpr hK'.measure_ne_top
  have hFinF : IsFiniteMeasure (μF.restrict I) := isFiniteMeasure_restrict.mpr hI.measure_ne_top
  have htrans (t : F) (ht : t ∈ I) :
      (∫⁻ x in K, g x ∂μ) ≤ ∫⁻ x in K', g (x + t • v) ∂μ := by
    let T (x : ι → F) := x + t • v
    have hT : MeasurePreserving T μ μ := measurePreserving_add_right μ (t • v)
    have hsub : T ⁻¹' K ⊆ K' := by
      intro x hx
      exact ⟨(T x, t), ⟨hx, ht⟩, add_sub_cancel_right x (t • v)⟩
    rw [← hT.setLIntegral_comp_preimage hK.isClosed.measurableSet hg]
    exact lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl
  have hmeas : Measurable (fun z : (ι → F) × F => g (z.1 + z.2 • v)) :=
    hg.comp (continuous_fst.add (continuous_snd.smul continuous_const)).measurable
  have h := calc
      (∫⁻ x in K, g x ∂μ) * μF I = ∫⁻ _ in I, (∫⁻ x in K, g x ∂μ) ∂μF :=
        (setLIntegral_const I _).symm
      _ ≤ ∫⁻ t in I, ∫⁻ x in K', g (x + t • v) ∂μ ∂μF := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hI.isClosed.measurableSet] with t ht using htrans t ht
      _ = ∫⁻ x in K', ∫⁻ t in I, g (x + t • v) ∂μF ∂μ :=
        (lintegral_lintegral_swap hmeas.aemeasurable).symm
      _ ≤ ∫⁻ _ in K', M ∂μ := lintegral_mono hLine
      _ = M * μ K' := setLIntegral_const _ _
  have htop : (∫⁻ x in K, g x ∂μ) * μF I < ∞ :=
    h.trans_lt (ENNReal.mul_lt_top hM hK'.measure_lt_top)
  by_contra! hn
  rw [top_le_iff.mp hn, ENNReal.top_mul hInz] at htop
  exact lt_irrefl _ htop

/-- A nonzero homogeneous polynomial on a finite-dimensional coordinate space
has a locally integrable small negative power of its value norm. -/
def HomogeneousPolynomialNegativePowerStatement (F : Type u) [NontriviallyNormedField F]
    [IsUltrametricDist F] [ProperSpace F] [MeasurableSpace F] [BorelSpace F]
    (ι : Type w) [Fintype ι] [MeasurableSpace (ι → F)] [BorelSpace (ι → F)] : Prop :=
  ∀ (p : MvPolynomial ι F) (d : ℕ), p.IsHomogeneous d → p ≠ 0 →
    ∃ δ : ℝ, 0 < δ ∧ ∀ (μ : Measure (ι → F)) [μ.IsAddHaarMeasure],
      LocallyIntegrable (fun x => ‖MvPolynomial.eval x p‖ ^ (-δ)) μ

theorem homogeneousPolynomialNegativePower : HomogeneousPolynomialNegativePowerStatement F ι := by
  intro p d hp hne
  obtain ⟨v, c, hc, hLine⟩ := homogeneousPolynomialLine p d hp hne
  let μF : Measure F := Measure.addHaar
  have : μF.IsAddHaarMeasure := inferInstanceAs (Measure.addHaar : Measure F).IsAddHaarMeasure
  obtain ⟨δ, hδ, hbound⟩ := polynomialNegativePower μF d ‖c‖ (norm_pos_iff.mpr hc)
  obtain ⟨M, hM, hbound⟩ := hbound (closedBall 0 1) (isCompact_closedBall _ _)
  let f (x : ι → F) : ℝ := ‖MvPolynomial.eval x p‖ ^ (-δ)
  have hf : Measurable f := (MvPolynomial.continuous_eval p).norm.measurable.pow_const _
  let g : (ι → F) → ℝ≥0∞ := ENNReal.ofReal ∘ f
  have hg : Measurable g := ENNReal.measurable_ofReal.comp hf
  have hLineBound (x : ι → F) : (∫⁻ t in closedBall 0 1, g (x + t • v) ∂μF) ≤ M := by
    obtain ⟨q, hqd, hqc, hqe⟩ := hLine x
    simpa only [g, f, Function.comp_apply, hqe] using hbound q hqd (hqc ▸ le_rfl)
  refine ⟨δ, hδ, fun μ _ => locallyIntegrable_iff.mpr ?_⟩
  intro K hK
  refine ⟨hf.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => ?_)).2 ?_⟩
  · exact Real.rpow_nonneg (norm_nonneg _) _
  · exact lintegral_lt_top_of_uniform_line_bound μ μF g hg v M hM hLineBound K hK

end Langlands.Analysis
