import Langlands.Covering.KazhdanPatterson.KPRankTwoSquareLocal
import Langlands.Covering.KazhdanPatterson.KPRankTwoLocalBessel
import Langlands.Analysis.SeveralComplex.ParametricIntegral

noncomputable section
open Set MeasureTheory Langlands.Analysis.SeveralComplex
open scoped ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Langlands.KazhdanPatterson.RankTwoMoments
variable {I X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [T2Space X]
  {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {v : I → X → ℂ}

/-- Test a family of functions against a kernel depending on a complex parameter. -/
def sampleTransform (μ : Measure X) (k : ℂ → X → ℂ) (v : I → X → ℂ) (i : I) (z : ℂ) : ℂ :=
  ∫ x, k z x * v i x ∂μ

private theorem sample_sum_le {C : Set X} (hC : IsCompact C) (hv : ∀ i, Continuous (v i))
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ (s : Finset I) (c : I → ℂ),
      (∫ x in C, ‖∑ i ∈ s, c i * v i x‖ ^ 2 ∂μ) ≤ B * ∑ i ∈ s, ‖c i‖ ^ 2)
    {k : X → ℂ} (hk : Continuous k) (hk₀ : ∀ x ∉ C, k x = 0)
    {L : ℝ} (hl : ∀ x ∈ C, ‖k x‖ ≤ L) (s : Finset I) :
    ∑ i ∈ s, ‖∫ x, k x * v i x ∂μ‖ ^ 2 ≤ μ.real C * ((B + 1) * L) ^ 2 := by
  let a (i : I) := ∫ x, k x * v i x ∂μ
  let c (i : I) := conj (a i)
  let u (x : X) := ∑ i ∈ s, c i * v i x
  let E := ∑ i ∈ s, ‖a i‖ ^ 2
  let D := B + 1
  have hu : Continuous u := by unfold u; fun_prop
  have he : (∫ x in C, k x * u x ∂μ) = (E : ℂ) := by
    simp only [u, E, Finset.mul_sum, Complex.ofReal_sum]
    rw [integral_finsetSum _ (f := fun i x => k x * (c i * v i x))
      (fun i _ => (hk.mul ((continuous_const (y := c i)).mul (hv i))).continuousOn.integrableOn_compact hC)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [mul_left_comm (k _) (c i), integral_const_mul]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [hk₀ x hx])]
    change conj (a i) * a i = _
    rw [mul_comm, Complex.mul_conj', Complex.ofReal_pow]
  have hE : 0 ≤ E := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hD : 0 ≤ D := by unfold D; positivity
  have hu₂ : (∫ x in C, ‖u x‖ ^ 2 ∂μ) ≤ B * E := by
    simpa only [u, E, c, Complex.norm_conj] using hb s c
  have hku : E ≤ ∫ x in C, ‖k x * u x‖ ∂μ := by
    have h := norm_integral_le_integral_norm (μ := μ.restrict C) (fun x => k x * u x)
    rwa [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hE] at h
  have hle : (2 * D) * E ≤ μ.real C * (D * L) ^ 2 + B * E := by
    refine (mul_le_mul_of_nonneg_left hku (by positivity : 0 ≤ 2 * D)).trans ?_
    rw [← integral_const_mul]
    have hi : IntegrableOn (fun x => ‖u x‖ ^ 2) C μ := (hu.norm.pow 2).continuousOn.integrableOn_compact hC
    have hconst : IntegrableOn (fun _ => (D * L) ^ 2) C μ := continuous_const.continuousOn.integrableOn_compact hC
    refine le_trans (setIntegral_mono_on ((hk.mul hu).norm.continuousOn.integrableOn_compact hC |>.const_mul _)
      (hconst.add hi) hC.isClosed.measurableSet ?_) ?_
    · intro x hx
      change 2 * D * ‖k x * u x‖ ≤ (D * L) ^ 2 + ‖u x‖ ^ 2
      rw [norm_mul]
      nlinarith [sq_nonneg (D * L - ‖u x‖), mul_le_mul_of_nonneg_left (hl x hx)
        (mul_nonneg hD (norm_nonneg (u x)))]
    · rw [integral_add' hconst hi, setIntegral_const, smul_eq_mul]
      exact add_le_add le_rfl hu₂
  change E ≤ _
  dsimp only [D] at hle
  nlinarith [mul_nonneg hB hE]

variable {k : ℂ → X → ℂ} {C : Set X}

omit [T2Space X] in
theorem differentiable_sampleTransform (hv : ∀ i, Continuous (v i)) (hC : IsCompact C)
    (hk : Continuous (fun p : ℂ × X => k p.1 p.2)) (h₀ : ∀ z, ∀ x ∉ C, k z x = 0)
    (hd : ∀ x, Differentiable ℂ (fun z => k z x)) (i : I) :
    Differentiable ℂ (sampleTransform μ k v i) := by
  let F (s : Fin 1 → ℂ) (x : X) := k (s 0) x * v i x
  have hc : Continuous (fun p : (Fin 1 → ℂ) × X => F p.1 p.2) :=
    by
      have h₁ : Continuous (fun p : (Fin 1 → ℂ) × X => k (p.1 0) p.2) :=
        hk.comp (f := fun p : (Fin 1 → ℂ) × X => (p.1 0,p.2)) (by fun_prop)
      unfold F
      fun_prop
  have hF (x : X) : Differentiable ℂ (fun s => F s x) :=
    ((hd x).comp (differentiable_apply 0)).mul_const _
  have hb (S : Set (Fin 1 → ℂ)) (hS : IsCompact S) : ∃ B, ∀ s ∈ S, ∀ x, ‖F s x‖ ≤ B := by
    obtain ⟨B,hB⟩ := (hS.prod hC).bddAbove_image hc.norm.continuousOn
    refine ⟨max B 0, fun s hs x => ?_⟩
    by_cases hx : x ∈ C
    · exact (hB ⟨(s,x),⟨hs,hx⟩,rfl⟩).trans (le_max_left _ _)
    · simp [F,h₀ _ x hx]
  let : IsFiniteMeasure (μ.restrict C) := ⟨by simpa using (hC.measure_lt_top : μ C < ⊤)⟩
  have he := differentiableOn_integral_of_bounded (μ.restrict C) F isOpen_univ
    (fun x => (hF x).differentiableOn)
    (fun s _ => (hc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun S _ => hb S)
  have hdiag : Differentiable ℂ (fun z : ℂ => (fun _ : Fin 1 => z)) := by fun_prop
  rw [← differentiableOn_univ]
  refine ((differentiableOn_univ.mp he).comp hdiag).differentiableOn.congr fun z _ => ?_
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero (μ := μ) (s := C)
    (f := fun x => k z x * v i x) (fun x hx => by simp [h₀ z x hx])).symm

/-- A jointly continuous kernel, entire in the parameter and supported in a common
compact set, turns the local square bound into square summable local estimates. -/
theorem LocalBessel.sample (h : LocalBessel μ v) (hC : IsCompact C)
    (hk : Continuous (fun p : ℂ × X => k p.1 p.2)) (h₀ : ∀ z, ∀ x ∉ C, k z x = 0)
    (hd : ∀ x, Differentiable ℂ (fun z => k z x)) :
    SquareLocal (fun i t => sampleTransform μ k v i t) := by
  obtain ⟨B,hB,hb⟩ := h.2 C hC
  obtain ⟨L,hL⟩ := ((isCompact_sphere (0:ℂ) 2).prod hC).bddAbove_image hk.norm.continuousOn
  refine SquareLocal.of_circle (differentiable_sampleTransform h.1 hC hk h₀ hd)
    (M := μ.real C * ((B + 1) * L) ^ 2) (fun z hz s => ?_)
  have hc : Continuous (k z) := hk.comp (continuous_const.prodMk continuous_id)
  exact sample_sum_le hC h.1 hB hb hc (h₀ z) (fun x hx =>
    hL ⟨(z,x),⟨by simpa only [Metric.mem_sphere, dist_zero_right] using hz,hx⟩,rfl⟩) s

end Langlands.KazhdanPatterson.RankTwoMoments
