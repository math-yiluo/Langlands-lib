import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # Testing a uniformly smoothed block expansion -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Topology

namespace Langlands.RealReductive

variable {I J X : Type*}

private theorem summable_tested_blocks (c : I → J → ℂ) (m a : J → ℂ)
    (hc : ∀ ν, HasSum (fun i => c i ν) (m ν) ∧ HasSum (fun i => ‖c i ν‖) ‖m ν‖)
    (ha : Summable (fun ν => m ν * a ν)) :
    HasSum (fun i => ∑' ν, c i ν * a ν) (∑' ν, m ν * a ν) := by
  let u := fun ν i => c i ν * a ν
  have hn (ν : J) : HasSum (fun i => ‖u ν i‖) ‖m ν * a ν‖ := by
    simp only [u, norm_mul]
    exact (hc ν).2.mul_right _
  have hs : Summable (Function.uncurry u) := by
    apply Summable.of_norm
    apply (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
    exact ⟨fun ν => (hn ν).summable, (summable_norm_iff.mpr ha).congr fun ν => (hn ν).tsum_eq.symm⟩
  have he : (∑' i, ∑' ν, u ν i) = ∑' ν, m ν * a ν := by
    rw [hs.tsum_comm]
    exact tsum_congr fun ν => ((hc ν).1.mul_right _).tsum_eq
  exact he ▸ hs.prod_symm.prod.hasSum

private theorem tendsto_weighted_blocks (d : I → ℂ) (hd : Summable d) (b : ℕ → I → ℂ)
    (hb : ∀ n i, ‖b n i‖ ≤ 1) (ht : ∀ i, Tendsto (fun n => b n i) atTop (𝓝 1)) :
    Tendsto (fun n => ∑' i, b n i * d i) atTop (𝓝 (∑' i, d i)) ∧
    ∀ n, Summable (fun i => b n i * d i) := by
  have h (n : ℕ) (i : I) : ‖b n i * d i‖ ≤ ‖d i‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb n i)
  refine ⟨tendsto_tsum_of_dominated_convergence (summable_norm_iff.mpr hd) ?_ (Eventually.of_forall h),
    fun n => .of_norm_bounded (summable_norm_iff.mpr hd) (h n)⟩
  intro i
  simpa only [one_mul] using (ht i).mul_const (d i)

variable [MeasurableSpace X] {μ : Measure X}

private theorem tendsto_tested_sums (g θ : X → ℂ) (χ : I → X → ℂ) (b : ℕ → I → ℂ)
    (S : Set X) (hS : ∀ x ∉ S, g x = 0) (hg : Integrable g μ)
    (hθ : Integrable (fun x => g x * θ x) μ) (hχ : ∀ i, Integrable (fun x => g x * χ i x) μ)
    (r : I → ℝ) (hr : ∀ i x, ‖χ i x‖ ≤ r i) (hs : ∀ n, Summable (fun i => ‖b n i‖ * r i))
    (hu : TendstoUniformlyOn (fun n x => ∑' i, b n i * χ i x) θ atTop S)
    (hd : ∀ n, Summable (fun i => b n i * ∫ x, g x * χ i x ∂μ)) :
    Tendsto (fun n => ∑' i, b n i * ∫ x, g x * χ i x ∂μ) atTop (𝓝 (∫ x, g x * θ x ∂μ)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, he⟩ := exists_pos_mul_lt hε (∫ x, ‖g x‖ ∂μ)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu (δ/2) (by positivity)] with n hn
  let F (s : Finset I) (x : X) := ∑ i ∈ s, b n i * χ i x
  have hF : TendstoUniformlyOn F (fun x => ∑' i, b n i * χ i x) atTop S := by
    apply tendstoUniformlyOn_tsum (hs n)
    intro i x _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hr i x) (norm_nonneg _)
  apply lt_of_le_of_lt _ he
  have hlim : Tendsto (fun s : Finset I => ∑ i ∈ s, b n i * ∫ x, g x * χ i x ∂μ) atTop
      (𝓝 (∑' i, b n i * ∫ x, g x * χ i x ∂μ)) := (hd n).hasSum
  apply le_of_tendsto (hlim.dist tendsto_const_nhds)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hF (δ/2) (by positivity)] with s hst
  have hI (i : I) (_ : i ∈ s) : Integrable (fun x => b n i * (g x * χ i x)) μ :=
    (hχ i).const_mul _
  have hE (x : X) : (∑ i ∈ s, b n i * (g x * χ i x)) = g x * F s x := by
    simp only [F, Finset.mul_sum, mul_left_comm (g x)]
  have hFs : Integrable (fun x => g x * F s x) μ := by
    simp_rw [← hE]
    exact integrable_finsetSum _ hI
  have hsum : (∑ i ∈ s, b n i * ∫ x, g x * χ i x ∂μ) = ∫ x, g x * F s x ∂μ := by
    simp_rw [← hE]
    rw [integral_finsetSum s hI]
    simp_rw [integral_const_mul]
  rw [hsum, dist_eq_norm, ← integral_sub hFs hθ, mul_comm _ δ, ← integral_const_mul]
  apply norm_integral_le_of_norm_le (hg.norm.const_mul δ)
  refine Eventually.of_forall fun x => ?_
  by_cases hx : x ∈ S
  · rw [← mul_sub, norm_mul, mul_comm, ← dist_eq_norm, dist_comm]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact (dist_triangle _ _ _).trans ((add_le_add (hn x hx).le (hst x hx).le).trans_eq
      (add_halves δ))
  · simp [hS x hx]

variable [TopologicalSpace X] [T2Space X] [OpensMeasurableSpace X] [IsLocallyFiniteMeasure μ]

/-- Test the finite numerators of compact blocks and pass to the uniform smoothing limit. -/
theorem hasSum_of_compactTraceBlocks (f D θ : X → ℂ) (hf : Continuous f)
    (hs : HasCompactSupport f) (hD : Continuous D) (hθ : ContinuousOn θ (tsupport f))
    (e : J → X → ℂ) (he : ∀ ν, Continuous (e ν)) (χ : I → X → ℂ) (c : I → J → ℂ)
    (hc : ∀ i, (Function.support (c i)).Finite)
    (hχ : ∀ i x, χ i x * D x = ∑ᶠ ν, c i ν * e ν x)
    (r : I → ℝ) (hr : ∀ i x, ‖χ i x‖ ≤ r i)
    (b : ℕ → I → ℂ) (hb : ∀ n i, ‖b n i‖ ≤ 1) (ht : ∀ i, Tendsto (fun n => b n i) atTop (𝓝 1))
    (hb' : ∀ n, Summable (fun i => ‖b n i‖ * r i))
    (hu : TendstoUniformlyOn (fun n x => ∑' i, b n i * χ i x) θ atTop (tsupport f))
    (m : J → ℂ) (hm : ∀ ν, HasSum (fun i => c i ν) (m ν) ∧ HasSum (fun i => ‖c i ν‖) ‖m ν‖)
    (ha : Summable (fun ν => m ν * ∫ x, f x * e ν x ∂μ)) :
    HasSum (fun ν => m ν * ∫ x, f x * e ν x ∂μ) (∫ x, f x * θ x * D x ∂μ) := by
  classical
  let g := fun x => f x * D x
  let a := fun ν => ∫ x, f x * e ν x ∂μ
  let d := fun i => ∫ x, g x * χ i x ∂μ
  have hblock (i : I) : Integrable (fun x => g x * χ i x) μ ∧ d i = ∑' ν, c i ν * a ν := by
    let s := (hc i).toFinset
    have hz (ν : J) (h : ν ∉ s) : c i ν = 0 := by simpa [s, Function.mem_support] using h
    have heq (x : X) : g x * χ i x = ∑ ν ∈ s, c i ν * (f x * e ν x) := by
      have hsub : Function.support (fun ν => c i ν * e ν x) ⊆ s :=
        Function.support_subset_iff'.mpr fun ν h => by simp [hz ν h]
      rw [show g x * χ i x = f x * (χ i x * D x) by unfold g; ring, hχ,
        finsum_eq_sum_of_support_subset _ hsub, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
    have hI (ν : J) (_ : ν ∈ s) : Integrable (fun x => c i ν * (f x * e ν x)) μ :=
      ((hf.mul (he ν)).integrable_of_hasCompactSupport (hs.mul_right (f' := e ν))).const_mul _
    unfold d
    simp_rw [heq]
    refine ⟨integrable_finsetSum s hI, ?_⟩
    rw [integral_finsetSum s hI, tsum_eq_sum (s := s) (fun ν h => by simp [hz ν h])]
    simp_rw [integral_const_mul]
    rfl
  have hsum : HasSum d (∑' ν, m ν * a ν) :=
    (summable_tested_blocks c m a hm ha).congr_fun (fun i => (hblock i).2)
  obtain ⟨hl, hd⟩ := tendsto_weighted_blocks d hsum.summable b hb ht
  have h0 (x : X) (hx : x ∉ tsupport f) : g x = 0 := by
    have : f x = 0 := Classical.byContradiction fun h => hx (subset_tsupport f h)
    simp [g, this]
  have hIθ : Integrable (fun x => g x * θ x) μ := by
    apply (integrableOn_iff_integrable_of_support_subset (s := tsupport f)
      (Function.support_subset_iff'.mpr fun x hx => by simp [h0 x hx])).mp
    exact ((hf.mul hD).continuousOn.mul hθ).integrableOn_compact hs
  have hlim := tendsto_tested_sums g θ χ b (tsupport f) h0
    ((hf.mul hD).integrable_of_hasCompactSupport (hs.mul_right (f' := D))) hIθ
    (fun i => (hblock i).1) r hr hb' hu hd
  have h := tendsto_nhds_unique hl hlim
  rw [hsum.tsum_eq] at h
  simp only [g, mul_right_comm (f _) (D _)] at h
  exact h ▸ ha.hasSum

end Langlands.RealReductive
