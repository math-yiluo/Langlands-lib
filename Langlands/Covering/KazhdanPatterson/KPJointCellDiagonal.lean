import Batteries.Tactic.OpenPrivate
import Langlands.Analysis.TraceClassKernelDiagonalProof

/-! # The diagonal of a trace-class summand by normalized cell indicators -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open MeasureTheory Filter Topology
open scoped ComplexConjugate InnerProductSpace
namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.Analysis.OperatorIdeals KernelDiagonal
open private norm_mul_conj_setAverage_le ae_summable_norm from
  Langlands.Analysis.TraceClassKernelDiagonalCore
open private integral_sq_norm_L2 from Langlands.Analysis.TraceClassKernelDiagonalProof

/-- A common sequence of measurable sets generating shrinking cells, chosen
independently of the test function and the spectral projection. -/
structure PeriodCells (X : Type*) [TopologicalSpace X] [MeasurableSpace X] where
  sets : ℕ → Set X
  measurable : ∀ n, MeasurableSet (sets n)
  basis : ∀ x, ∀ U ∈ 𝓝 x, ∃ n, x ∈ sets n ∧ sets n ⊆ U

namespace PeriodCells
variable {X ι : Type*} [TopologicalSpace X] [MeasurableSpace X] (B : PeriodCells X)
    (μ : Measure X) [IsFiniteMeasure μ]

instance [SecondCountableTopology X] [BorelSpace X] : Nonempty (PeriodCells X) := by
  obtain ⟨b,hb,hn⟩ := exists_nhds_basis_seq (X := X)
  exact ⟨⟨b,hb,hn⟩⟩

/-- The cell about `x` at level `m`, normalized to integral one for non-null cells. -/
def vector (m : ℕ) (x : X) : Lp ℂ 2 μ :=
  (((μ.real (cell B.sets m x))⁻¹ : ℝ) : ℂ) •
    indicatorConstLp 2 (measurableSet_cell B.measurable m x) (measure_ne_top μ _) (1 : ℂ)

theorem inner_vector (m : ℕ) (x : X) (v : Lp ℂ 2 μ) :
    inner ℂ (B.vector μ m x) v = ⨍ y in cell B.sets m x, v y ∂μ := by
  rw [vector, inner_smul_left, Complex.conj_ofReal, L2.inner_indicatorConstLp_one,
    setAverage_eq, Complex.real_smul]

variable {μ}

private theorem inner_series {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} {a b : ι → Lp ℂ 2 μ}
    (hT : ∀ z, HasSum (fun i => inner ℂ (b i) z • a i) (T z)) (m : ℕ) (x : X) :
    inner ℂ (B.vector μ m x) (T (B.vector μ m x)) = ∑' i,
      (⨍ y in cell B.sets m x, a i y ∂μ) * conj (⨍ y in cell B.sets m x, b i y ∂μ) := by
  have h := (innerSL ℂ (B.vector μ m x)).hasSum (hT (B.vector μ m x))
  rw [← innerSL_apply_apply, ← h.tsum_eq]
  apply tsum_congr
  intro i
  rw [innerSL_apply_apply, inner_smul_right, ← inner_conj_symm (𝕜 := ℂ) (b i) (B.vector μ m x),
    inner_vector, inner_vector, mul_comm]

variable [BorelSpace X]

omit [IsFiniteMeasure μ] in
private theorem ae_limit [Countable ι] {ν : Measure X} [IsFiniteMeasure ν]
    {a b : ι → X → ℂ} (ha : ∀ i, MemLp (a i) 2 ν) (hb : ∀ i, MemLp (b i) 2 ν)
    (hW : Summable fun i => ∫ x, ‖energy (a i x) (b i x)‖ ∂ν) :
    ∀ᵐ x ∂ν, Tendsto (fun m => ∑' i,
      (⨍ y in cell B.sets m x, a i y ∂ν) * conj (⨍ y in cell B.sets m x, b i y ∂ν))
      atTop (𝓝 (∑' i, a i x * conj (b i x))) := by
  classical
  let w (i : ι) (y : X) := energy (a i y) (b i y)
  have hw₀ i y : 0 ≤ w i y := energy_nonneg _ _
  have ha₂ i := (memLp_two_iff_integrable_sq_norm (ha i).aestronglyMeasurable).1 (ha i)
  have hb₂ i := (memLp_two_iff_integrable_sq_norm (hb i).aestronglyMeasurable).1 (hb i)
  have hw (i : ι) : Integrable (w i) ν := ((ha₂ i).add (hb₂ i)).div_const 2
  let tail (F : Finset ι) (y : X) := ∑' i : ↥(F : Set ι)ᶜ, w i y
  have ht (F : Finset ι) : Integrable (tail F) ν :=
    integrable_tsum_of_summable_integral_norm (fun i => hw i) (hW.subtype _)
  have haL i := (ha i).integrable (by norm_num)
  have hbL i := (hb i).integrable (by norm_num)
  have hta := ae_all_iff.2 fun i => ae_tendsto_setAverage_cell_complex ν B.measurable B.basis (haL i)
  have htb := ae_all_iff.2 fun i => ae_tendsto_setAverage_cell_complex ν B.measurable B.basis (hbL i)
  have htt := ae_all_iff.2 fun F => ae_tendsto_setAverage_cell ν B.measurable B.basis (ht F)
  filter_upwards [ae_measure_cell_ne_zero (B := B.sets) ν, hta, htb, htt,
    ae_summable_norm hw hW] with x hx₀ hxa hxb hxt hxw
  have hws : Summable fun i => w i x := hxw.congr (fun i => Real.norm_of_nonneg (hw₀ i x))
  have hsum : Summable fun i => a i x * conj (b i x) :=
    hws.of_norm_bounded fun i => norm_mul_conj_le_energy _ _
  let v (m : ℕ) (i : ι) := (⨍ y in cell B.sets m x, a i y ∂ν) * conj (⨍ y in cell B.sets m x, b i y ∂ν)
  have hv (i : ι) : Tendsto (fun m => v m i) atTop (𝓝 (a i x * conj (b i x))) :=
    (hxa i).mul ((Complex.continuous_conj.tendsto _).comp (hxb i))
  have htail (F : Finset ι) (m : ℕ) :
      ‖(∑' i, v m i) - ∑ i ∈ F, v m i‖ ≤ ⨍ y in cell B.sets m x, tail F y ∂ν := by
    let A := cell B.sets m x
    let e (i : ι) := ⨍ y in A, w i y ∂ν
    have hle (i : ι) : ‖v m i‖ ≤ e i := norm_mul_conj_setAverage_le (hx₀ m)
      (haL i) (hbL i) (ha₂ i) (hb₂ i)
    have hi := summable_integral_norm_mono_measure (ν := ν.restrict A) Measure.restrict_le_self hw hW
    have he : Summable e := by
      simpa only [e, setAverage_eq, smul_eq_mul, Real.norm_of_nonneg (hw₀ _ _)] using
        hi.mul_left (ν.real A)⁻¹
    have hvs : Summable (v m) := he.of_norm_bounded hle
    have htail' : ∑' i : ↥(F : Set ι)ᶜ, e i = ⨍ y in A, tail F y ∂ν := by
      simp only [e, setAverage_eq, smul_eq_mul, tsum_mul_left, tail]
      rw [integral_tsum_of_summable_integral_norm (μ := ν.restrict A)
        (F := fun i : ↥(F : Set ι)ᶜ => w i) (fun i => (hw i).integrableOn) (hi.subtype _)]
    rw [← hvs.sum_add_tsum_compl (s := F), add_sub_cancel_left, ← htail']
    exact tsum_of_norm_bounded (he.subtype (F : Set ι)ᶜ).hasSum (fun i => hle i)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h₁ := tendsto_tsum_compl_atTop_zero (fun i => w i x)
  have h₂ :=
    ((Tendsto.sub hsum.hasSum (tendsto_const_nhds (x := ∑' i, a i x * conj (b i x)))).norm)
  have h₃ := h₁.add h₂
  simp only [sub_self, norm_zero, add_zero] at h₃
  obtain ⟨F,hF⟩ := (h₃.eventually (gt_mem_nhds hε)).exists
  have hfin := tendsto_finsetSum F (fun i _ => hv i)
  have hh := (hxt F).add ((hfin.sub (tendsto_const_nhds
    (x := ∑' i, a i x * conj (b i x)))).norm)
  filter_upwards [hh.eventually (gt_mem_nhds hF)] with m hm
  rw [dist_eq_norm]
  have ht := dist_triangle (∑' i, v m i) (∑ i ∈ F, v m i) (∑' i, a i x * conj (b i x))
  simp only [dist_eq_norm] at ht
  exact lt_of_le_of_lt (ht.trans
    (add_le_add (htail F m) le_rfl)) hm

/-- A trace-class operator admits an integrable diagonal of total integral its
trace, recovered pointwise almost everywhere by matrix coefficients of the cells. -/
theorem trace_diagonal (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (hT : IsTraceClass T) :
    ∃ d : X → ℂ, Integrable d μ ∧ (∫ x, d x ∂μ) = operatorTrace T ∧
      ∀ᵐ x ∂μ, Tendsto (fun m => inner ℂ (B.vector μ m x) (T (B.vector μ m x))) atTop (𝓝 (d x)) := by
  obtain ⟨ι, hι, a, b, ha, hb, happly, htrace⟩ := exists_traceClass_expansion (Lp ℂ 2 μ) T hT
  let _ : Countable ι := hι
  let w (i : ι) (x : X) := energy (a i x) (b i x)
  have ha₂ (i : ι) := (memLp_two_iff_integrable_sq_norm (Lp.memLp (a i)).aestronglyMeasurable).1
    (Lp.memLp (a i))
  have hb₂ (i : ι) := (memLp_two_iff_integrable_sq_norm (Lp.memLp (b i)).aestronglyMeasurable).1
    (Lp.memLp (b i))
  have hw (i : ι) : Integrable (w i) μ := ((ha₂ i).add (hb₂ i)).div_const 2
  have hws : Summable (fun i => ∫ x, ‖w i x‖ ∂μ) := by
    have hEq (i : ι) : (∫ x, ‖w i x‖ ∂μ) = (‖a i‖ ^ 2 + ‖b i‖ ^ 2) / 2 := by
      have hn (x : X) : ‖w i x‖ = w i x := Real.norm_of_nonneg (energy_nonneg _ _)
      simp only [hn]
      simp only [w, energy, integral_div, integral_add (ha₂ i) (hb₂ i), integral_sq_norm_L2]
    simpa only [hEq] using (ha.add hb).div_const 2
  let g (i : ι) (x : X) := a i x * conj (b i x)
  have hg (i : ι) : Integrable (g i) μ := by
    change Integrable (fun x => inner ℂ (b i x) (a i x)) μ
    exact L2.integrable_inner (b i) (a i)
  have hgs : Summable (fun i => ∫ x, ‖g i x‖ ∂μ) := hws.of_nonneg_of_le
    (fun _ => integral_nonneg fun _ => norm_nonneg _)
    (fun i => integral_mono (hg i).norm (hw i).norm fun _ =>
      (norm_mul_conj_le_energy _ _).trans (Real.le_norm_self _))
  have hd : Integrable (fun x => ∑' i, g i x) μ := integrable_tsum_of_summable_integral_norm hg hgs
  refine ⟨_,hd,?_,?_⟩
  · rw [← htrace.tsum_eq]
    simpa only [L2.inner_def, RCLike.inner_apply, g] using
      (integral_tsum_of_summable_integral_norm hg hgs).symm
  · simp_rw [B.inner_series happly]
    exact B.ae_limit (fun i => Lp.memLp (a i)) (fun i => Lp.memLp (b i)) hws

end PeriodCells
end Langlands.KazhdanPatterson.RankTwoMoments
