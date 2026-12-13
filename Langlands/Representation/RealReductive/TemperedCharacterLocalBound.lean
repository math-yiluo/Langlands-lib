import Langlands.Representation.RealReductive.RegularCharacterTranslation
import Langlands.Representation.RealReductive.TemperedTraceAverage

/-! # Local lower estimates for tempered characters are controlled by the spherical function -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Set Filter Langlands.Analysis Langlands.Analysis.OperatorIdeals
open scoped Manifold ContDiff Topology Pointwise

namespace Langlands.RealReductive

open RealReductiveGroup

universe u v w

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- On each fixed two-sided neighborhood of a variable point, any uniform lower
bound on the real part after a rotation is at most a constant times `φ` at the point. -/
def HasSphericalTestBound (φ : G → ℝ) (Θ : G → ℂ) : Prop :=
  ∀ U ∈ 𝓝 (1 : G), ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : G) (c : ℂ), ‖c‖ ≤ 1 → ∀ b : ℝ,
    (∀ y ∈ U, ∀ z ∈ U, b ≤ (c * Θ (y * x * z)).re) → b ≤ φ x * C

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {R : RealReductiveGroup 𝔸 G} [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
  {μ : Measure R.zeroGroup} [μ.IsHaarMeasure] {π : HilbertRepresentation.{v, w} G}
  {Θ : R.zeroGroup → ℂ}

private theorem exists_translated_trace (hR : R.IsInnerType)
    (hΘ : IsRegularCharacterFunction π 1 μ Θ) (f : TestFunction R 1) :
    ∃ T : π.Space →L[ℂ] π.Space, IsTraceClass T ∧ ∀ x : R.zeroGroup,
      Integrable (fun y : R.zeroGroup => f.val (y : G) * Θ (x * y)) μ ∧
      operatorTrace ((π.action (x : G)).comp T) =
        ∫ y : R.zeroGroup, f.val (y : G) * Θ (x * y) ∂μ := by
  obtain ⟨T, hT, -, hI⟩ := hΘ.2.2 _ f.property
  refine ⟨T, hT, fun x => ?_⟩
  let fx := R.leftTranslateTestFunction hR x f
  have he (y : R.zeroGroup) : fx.val ((x * y : R.zeroGroup) : G) = f.val (y : G) := by
    simp only [fx, leftTranslateTestFunction_apply, Subgroup.coe_mul, inv_mul_cancel_left]
  obtain ⟨Tx, -, htr, hIx⟩ := hΘ.2.2 _ fx.property
  have hTx : Tx = (π.action (x : G)).comp T := by
    ext1 v
    rw [(hIx v).2, ContinuousLinearMap.comp_apply, (hI v).2,
      ← (π.action (x : G)).integral_comp_comm (hI v).1,
      ← integral_mul_left_eq_self (μ := μ) (fun y : R.zeroGroup =>
        fx.val (y : G) • π.action (y : G) v) x]
    apply integral_congr_ae (ae_of_all _ fun y => ?_)
    rw [he, Subgroup.coe_mul, map_mul, map_smul]
    rfl
  constructor
  · simpa only [he] using (hΘ.2.1 _ fx.property).comp_mul_left x
  · rw [← hTx, htr]
    simpa only [he] using (integral_mul_left_eq_self (μ := μ)
      (fun y : R.zeroGroup => fx.val (y : G) * Θ y) x).symm

private theorem exists_local_trace (hR : R.IsInnerType)
    (hΘ : IsRegularCharacterFunction π 1 μ Θ) (V : Set R.zeroGroup) (hV : V ∈ 𝓝 1) :
    ∃ (T : π.Space →L[ℂ] π.Space) (m : ℝ), IsTraceClass T ∧ 0 < m ∧
      ∀ (x : R.zeroGroup) (c : ℂ), ‖c‖ ≤ 1 → ∀ b : ℝ,
      (∀ y ∈ V, b ≤ (c * Θ (x * y)).re) →
        m * b ≤ ‖operatorTrace ((π.action (x : G)).comp T)‖ := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  let S := R.zeroReductive hR
  let := S.expChartedSpace
  have := S.isManifold ∞
  let := R.t2Space
  obtain ⟨a, -, ha⟩ := (SmoothBumpFunction.nhds_basis_tsupport
    (I := 𝓘(ℝ, S.lieAlgebra)) (1 : R.zeroGroup)).mem_iff.mp hV
  have hφ := ofReal_mem_testFunction_zeroReductive hR a.contMDiff a.hasCompactSupport
  let f : TestFunction R 1 := ⟨R.extendTestFunction hR 1 (fun x => (a x : ℂ)),
    R.extendTestFunction_mem_testFunction hR 1 (by simpa using
      (continuous_const : Continuous (fun _ : R.splitComponent => (1 : ℂ)))) hφ⟩
  have he (x : R.zeroGroup) : f.val (x : G) = (a x : ℂ) :=
    congrFun (R.extendTestFunction_restrict hR 1 (fun y => (a y : ℂ))) x
  obtain ⟨T, hT, htr⟩ := exists_translated_trace hR hΘ f
  have hpos : 0 < ∫ y, a y ∂μ := a.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    a.hasCompactSupport (fun _ => a.nonneg) (show a 1 ≠ 0 by simp)
  refine ⟨T, _, hT, hpos, fun x c hc b hb => ?_⟩
  obtain ⟨hint, htrace⟩ := htr x
  let F (y : R.zeroGroup) := c * (f.val (y : G) * Θ (x * y))
  have hF : Integrable F μ := hint.const_mul c
  calc
    _ = ∫ y, a y * b ∂μ := (integral_mul_const _ _).symm
    _ ≤ ∫ y, (F y).re ∂μ := by
      refine integral_mono ((a.continuous.integrable_of_hasCompactSupport
        a.hasCompactSupport).mul_const b) hF.re fun y => ?_
      change a y * b ≤ (c * (f.val (y : G) * Θ (x * y))).re
      rw [he, mul_left_comm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      by_cases hy : y ∈ V
      · exact mul_le_mul_of_nonneg_left (hb y hy) a.nonneg
      · rw [image_eq_zero_of_notMem_tsupport (mt (@ha y) hy), zero_mul, zero_mul]
    _ = (c * operatorTrace ((π.action (x : G)).comp T)).re := by
      rw [htrace, ← integral_const_mul]
      exact Complex.reCLM.integral_comp_comm hF
    _ ≤ _ := (Complex.re_le_norm _).trans (by
      rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) hc)

set_option maxHeartbeats 600000 in
/-- Uniform local lower bounds for rotated tempered characters are controlled by Ξ. -/
theorem IsTempered.hasSphericalTestBound (h : IsTempered R π μ)
    (hR : R.IsInnerType) (d : R.IwasawaCoordinates)
    (hΘ : IsRegularCharacterFunction π 1 μ Θ) :
    HasSphericalTestBound (fun g : R.zeroGroup => sphericalXi d (g : G)) Θ := by
  let := R.t2Space
  let := R.secondCountableTopology_zeroGroup
  intro U hU
  obtain ⟨V, hVo, h1, hV⟩ := exists_open_nhds_one_mul_subset hU
  obtain ⟨T, m, hT, hm, hl⟩ := exists_local_trace hR hΘ V (hVo.mem_nhds h1)
  obtain ⟨hcont, C, hC, hu⟩ := h.traceAverage_le hR d T hT
  let K₀ := R.maximalCompact.subgroupOf R.zeroGroup
  let e : R.maximalCompact ≃ₜ* K₀ := R.maximalCompactZeroGroupEquiv
  let : CompactSpace K₀ := e.surjective.compactSpace e.continuous
  let : SecondCountableTopology K₀ :=
    TopologicalSpace.Subtype.secondCountableTopology (K₀ : Set R.zeroGroup)
  let ν := HarishChandraSchwartz.normalizedHaar K₀
  let E := {z : K₀ × K₀ | (z.1 : R.zeroGroup) ∈ V ∧ (z.2 : R.zeroGroup) ∈ V}
  have ho : IsOpen E := (hVo.preimage (continuous_subtype_val.comp continuous_fst)).inter
    (hVo.preimage (continuous_subtype_val.comp continuous_snd))
  have hp : 0 < (ν.prod ν).real E := ENNReal.toReal_pos
    (ho.measure_pos (ν.prod ν) ⟨(1,1), h1, h1⟩).ne' (measure_ne_top _ _)
  refine ⟨C / ((ν.prod ν).real E * m), div_nonneg hC (mul_pos hp hm).le, ?_⟩
  intro x c hc b hb
  let f (z : K₀ × K₀) := ‖operatorTrace ((π.action
    (((z.1 : R.zeroGroup) * x * (z.2 : R.zeroGroup)) : G)).comp T)‖
  have hf : Continuous f := hcont.norm.comp
    (((continuous_subtype_val.comp continuous_fst).mul continuous_const).mul
      (continuous_subtype_val.comp continuous_snd))
  have hi : Integrable f (ν.prod ν) := hf.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  rw [← mul_div_assoc, le_div_iff₀ (mul_pos hp hm), mul_comm b, mul_assoc]
  calc
    _ = ∫ _ in E, m * b ∂ν.prod ν := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ z in E, f z ∂ν.prod ν := by
      refine setIntegral_mono_on (integrable_const _).integrableOn hi.integrableOn
        ho.measurableSet fun z hz => hl ((z.1 : R.zeroGroup) * x * (z.2 : R.zeroGroup)) c hc b ?_
      intro y hy
      rw [mul_assoc _ (z.2 : R.zeroGroup)]
      exact hb _ (hV ⟨_, hz.1, 1, h1, mul_one _⟩) _ (hV ⟨_, hz.2, _, hy, rfl⟩)
    _ ≤ ∫ z, f z ∂ν.prod ν := setIntegral_le_integral hi (.of_forall fun _ => norm_nonneg _)
    _ ≤ _ := hu x

/-- The same estimate in the ambient group when the slice is full. -/
theorem IsTempered.hasSphericalTestBound_full (h : IsTempered R π μ)
    (hR : R.IsInnerType) (d : R.IwasawaCoordinates) (h₀ : R.zeroGroup = ⊤)
    (hΘ : IsRegularCharacterFunction π 1 μ Θ) :
    HasSphericalTestBound (sphericalXi d) (Θ ∘ (R.fullSliceEquiv h₀).symm) := by
  let e := R.fullSliceEquiv h₀
  intro U hU
  have hv : e ⁻¹' U ∈ 𝓝 1 := by
    have he : ContinuousAt e 1 := e.continuous.continuousAt
    exact he (show U ∈ 𝓝 (e 1) by rwa [map_one])
  obtain ⟨C, hC, hu⟩ := h.hasSphericalTestBound hR d hΘ _ hv
  refine ⟨C, hC, fun x c hc b hb => ?_⟩
  have he := hu (e.symm x) c hc b (by
    intro y hy z hz
    simpa only [Function.comp_apply, map_mul, e, ContinuousMulEquiv.symm_apply_apply] using hb (e y) hy (e z) hz)
  change b ≤ sphericalXi d (e (e.symm x)) * C at he
  rwa [e.apply_symm_apply] at he

end Langlands.RealReductive
