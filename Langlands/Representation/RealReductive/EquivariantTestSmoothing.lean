import Mathlib.RepresentationTheory.Basic
import Langlands.Analysis.NormalizedAverageApproximation
import Langlands.Analysis.SmoothCompactKernelConvolutionProof
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Right smoothing of equivariant families of tests -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Filter Set Langlands.Analysis
open scoped Manifold ContDiff Topology Pointwise

namespace Langlands.RealReductive.OrderZero

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H]
  [SecondCountableTopology H] [ChartedSpace V H] [LieGroup 𝓘(ℝ, V) ∞ H]
  [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [μ.IsHaarMeasure]

/-- Normalize a smooth bump for integration in the inverse variable. -/
private theorem kernel {U : Set H} (hu : U ∈ 𝓝 (1 : H)) :
    ∃ a : H → ℂ, ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,ℂ) ∞ a ∧ HasCompactSupport a ∧
      (∀ y, a y ≠ 0 → y ∈ U) ∧ (∫ y, a y⁻¹ ∂μ) = 1 ∧ (∫ y, ‖a y⁻¹‖ ∂μ) = 1 := by
  obtain ⟨C, hC, hC1⟩ := exists_compact_mem_nhds (1 : H)
  obtain ⟨s, hs, ho, h1⟩ := mem_nhds_iff.mp (inter_mem hu hC1)
  obtain ⟨b, hb, hr, hbs, hb1⟩ := exists_contMDiff_support_eq_eq_one_iff 𝓘(ℝ,V)
    (n := ⊤) ho isClosed_singleton (singleton_subset_iff.mpr h1)
  have hbc : HasCompactSupport b := hC.of_isClosed_subset isClosed_closure
    (closure_minimal (hbs ▸ fun y hy => (hs hy).2) hC.isClosed)
  let c := ∫ y, b y⁻¹ ∂μ
  have h0 (x) : 0 ≤ b x := (hr ⟨x, rfl⟩).1
  have hc : 0 < c := (hb.continuous.comp continuous_inv).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (hbc.comp_homeomorph (Homeomorph.inv H)) (fun y => h0 _) (x := 1) (by
      simp [(hb1 1).mp rfl])
  refine ⟨fun y => ((b y / c : ℝ) : ℂ), ?_, ?_, ?_, ?_, ?_⟩
  · simp only [div_eq_mul_inv]
    exact Complex.ofRealCLM.contDiff.contMDiff.comp (hb.mul contMDiff_const)
  · apply hbc.mono
    intro y hy
    exact fun h => hy (by simp [show b y = 0 from h])
  · intro y hy
    apply (hs (a := y) ?_).1
    rw [← hbs]
    exact fun h => hy (by simp [show b y = 0 from h])
  · rw [integral_complex_ofReal, integral_div, show (∫ y, b y⁻¹ ∂μ) = c from rfl, div_self hc.ne']
    simp
  · simp_rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg (h0 _) hc.le)]
    exact (integral_div _ _).trans (div_self hc.ne')

variable {K E : Type*} [Group K] [AddCommGroup E] [Module ℂ E]
  (j : K →* H) (η : Representation ℂ K E)

/-- If the pairing with a locally integrable function vanishes for smooth compactly
supported equivariant families, it vanishes for continuous compactly supported ones. -/
theorem continuous_pairing_zero {D : H → ℂ} (hd : LocallyIntegrable D μ)
    (hz : ∀ F : E →ₗ[ℂ] (H → ℂ),
      (∀ x, ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,ℂ) ∞ (F x) ∧ HasCompactSupport (F x)) →
      (∀ k x g, F (η k x) g = F x ((j k)⁻¹ * g)) → ∀ x, (∫ g, F x g * D g ∂μ) = 0)
    (F : E →ₗ[ℂ] (H → ℂ)) (hf : ∀ x, Continuous (F x) ∧ HasCompactSupport (F x))
    (he : ∀ k x g, F (η k x) g = F x ((j k)⁻¹ * g)) (x : E) :
    (∫ g, F x g * D g ∂μ) = 0 := by
  obtain ⟨C, hC, hC1⟩ := exists_compact_mem_nhds (1 : H)
  obtain ⟨U, hU, hmono⟩ := (𝓝 (1 : H)).exists_antitone_basis
  choose a ha hac has ha1 han using fun n => kernel (V := V) μ (inter_mem (hU.mem_of_mem (i := n) trivial) hC1)
  have hs (n : ℕ) (z : E) := smoothCompactKernelConvolution V H ℂ μ
    ⟨F z, (hf z).1⟩ (a n) (ha n) (hac n)
  let A (n : ℕ) : E →ₗ[ℂ] (H → ℂ) :=
    { toFun := fun z g => ∫ y, a n (y⁻¹ * g) • F z y ∂μ
      map_add' := fun z t => by
        funext g
        simp only [map_add, Pi.add_apply, smul_add]
        exact integral_add ((hs n z).1 g) ((hs n t).1 g)
      map_smul' := fun c z => by
        funext g
        simp only [map_smul, Pi.smul_apply, RingHom.id_apply]
        simp_rw [smul_comm (a n _) c, integral_smul] }
  have heq (n : ℕ) (z : E) (g : H) : A n z g = ∫ y, a n y⁻¹ • F z (g * y) ∂μ := by
    change (∫ y, a n (y⁻¹ * g) • F z y ∂μ) = _
    rw [← integral_mul_left_eq_self _ g]
    simp [mul_assoc]
  have hzero (n : ℕ) (z : E) (g : H) (hg : g ∉ tsupport (F z) * C) : A n z g = 0 := by
    change (∫ y, a n (y⁻¹ * g) • F z y ∂μ) = _
    refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
    change a n (y⁻¹ * g) • F z y = 0
    by_cases h : a n (y⁻¹ * g) = 0
    · rw [h, zero_smul]
    have hy : y ∉ tsupport (F z) := fun h' => hg
      ⟨y, h', y⁻¹ * g, (has n _ h).2, mul_inv_cancel_left y g⟩
    rw [image_eq_zero_of_notMem_tsupport hy, smul_zero]
  have hz' (n : ℕ) : (∫ g, A n x g * D g ∂μ) = 0 := by
    refine hz (A n) (fun z => ⟨(hs n z).2,
      HasCompactSupport.intro ((hf z).2.mul hC) (hzero n z)⟩) ?_ x
    intro k z g
    simp only [heq, he, mul_assoc]
  have hi (n : ℕ) (g : H) : Integrable (fun y => a n y⁻¹ • F x (g * y)) μ :=
    (((ha n).continuous.comp continuous_inv).smul
      ((hf x).1.comp (continuous_const.mul continuous_id))).integrable_of_hasCompactSupport
      ((hac n).comp_homeomorph (Homeomorph.inv H)).smul_right
  have hlim (g : H) : Tendsto (fun n => A n x g) atTop (𝓝 (F x g)) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    have ht : Tendsto (fun y => F x (g * y⁻¹)) (𝓝 1) (𝓝 (F x g)) := by
      simpa [Function.comp_def] using ((hf x).1.comp (continuous_const.mul continuous_inv) :
        Continuous fun y => F x (g * y⁻¹)).continuousAt.tendsto (x := 1)
    have hε' := half_pos hε
    have Hε := Metric.tendsto_nhds.mp ht _ hε'
    obtain ⟨m, -, hm⟩ := hU.mem_iff.mp Hε
    filter_upwards [eventually_ge_atTop m] with n hn
    rw [dist_eq_norm, heq]
    refine lt_of_le_of_lt (NormalizedAverage.norm_integral_smul_sub_le
      (fun y => a n y⁻¹) (fun y => F x (g * y)) _ (hi n g)
      (((ha n).continuous.comp continuous_inv).integrable_of_hasCompactSupport
        ((hac n).comp_homeomorph (Homeomorph.inv H))) (ha1 n) (han n) ?_) (half_lt_self hε)
    intro y hy
    rw [← dist_eq_norm]
    apply le_of_lt
    simpa only [Set.mem_ofPred_eq, inv_inv] using hm (hmono hn (has n _ hy).1)
  obtain ⟨B,hB⟩ := (hf x).2.exists_bound_of_continuousOn (hf x).1.continuousOn
  have hB' (y : H) : ‖F x y‖ ≤ max B 0 := by
    by_cases hy : y ∈ tsupport (F x)
    · exact (hB y hy).trans (le_max_left _ _)
    rw [image_eq_zero_of_notMem_tsupport hy, norm_zero]
    exact le_max_right _ _
  let S := tsupport (F x) * C
  have hS : IsCompact S := (hf x).2.mul hC
  have hdom := ((hd.integrableOn_isCompact hS).integrable_indicator hS.measurableSet).norm.const_mul
    (max B 0)
  have ht := tendsto_integral_of_dominated_convergence (F := fun n g => A n x g * D g)
    (f := fun g => F x g * D g)
    (fun g => max B 0 * ‖S.indicator D g‖)
    (fun n => ((hs n x).2.continuous.aestronglyMeasurable.mul hd.aestronglyMeasurable) :
      ∀ n, AEStronglyMeasurable (fun g => A n x g * D g) μ) hdom
    (fun n => Eventually.of_forall fun g => by
      change ‖A n x g * D g‖ ≤ max B 0 * ‖S.indicator D g‖
      by_cases hg : g ∈ S
      · rw [indicator_of_mem hg, norm_mul, heq]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        calc
          _ ≤ ∫ y, ‖a n y⁻¹‖ * max B 0 ∂μ := norm_integral_le_of_norm_le
            ((((ha n).continuous.comp continuous_inv).integrable_of_hasCompactSupport
              ((hac n).comp_homeomorph (Homeomorph.inv H))).norm.mul_const _)
            (Eventually.of_forall fun y => by
              rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hB' _) (norm_nonneg _))
          _ = _ := by rw [integral_mul_const, han, one_mul]
      · simp [indicator_of_notMem hg, hzero n x g hg])
    (Eventually.of_forall fun g => (hlim g).mul_const (D g))
  simp_rw [hz'] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

end Langlands.RealReductive.OrderZero
