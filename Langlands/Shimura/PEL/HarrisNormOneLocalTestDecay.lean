import Langlands.Analysis.ManifoldTestDistribution
import Langlands.Shimura.PEL.HarrisNormOneTemperedManifold
import Langlands.Shimura.PEL.HarrisRegularCharacterLocalization
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Local detection by smooth norm-one tests -/

noncomputable section

open NumberField Algebra MeasureTheory MeasureTheory.Measure Filter Set
open Langlands.Analysis
open scoped Classical ContDiff Manifold Matrix.Norms.Operator Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

namespace Langlands.Shimura.KottwitzReal

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G₁" => ↥(normOne σ)
local notation "𝔧" => normOneMatrixLie D C
local notation "I₁" => 𝓘(ℝ, ↥𝔧)
local notation "Test" => ManifoldTestFunction I₁ G₁

private local instance : T2Space G₁ := by
  let : Module.Finite ℚ A := D.finite_rat
  exact t2Space_normOne σ

private local instance : SecondCountableTopology G₁ := by
  let : Module.Finite ℚ A := D.finite_rat
  exact secondCountableTopology_normOne σ

private local instance : IsTopologicalGroup G₁ := by
  let : Module.Finite ℚ A := D.finite_rat
  infer_instance

private local instance : LocallyCompactSpace G₁ := by
  let : Module.Finite ℚ A := D.finite_rat
  exact locallyCompactSpace_normOne σ

private local instance : ChartedSpace ↥𝔧 G₁ := normOneChartedSpace D C

/-- Uniform bounds for each fixed smooth compact test force any joint local
limit of the rescaled functions, with a scale tending to zero, to vanish. -/
def HarrisNormOneLocalTestDecayStatement : Prop :=
  ∀ (μ : Measure G₁), μ.IsHaarMeasure →
    ∀ (F : ℝ → G₁ → ℂ),
      (∀ f : Test, ∃ B : ℝ, ∀ t : ℝ, 0 ≤ t →
        Integrable (fun y => (f : G₁ → ℂ) y * F t y) μ ∧
        ‖∫ y, (f : G₁ → ℂ) y * F t y ∂μ‖ ≤ B) →
      ∀ (T : ℕ → ℝ) (s : ℝ → ℝ) (y₀ : G₁) (l : ℂ),
        Tendsto T atTop atTop → Tendsto s atTop (𝓝 0) →
        Tendsto (fun p : ℕ × G₁ => (s (T p.1) : ℂ) * F (T p.1) p.2)
          (atTop ×ˢ 𝓝 y₀) (𝓝 l) → l = 0

theorem harrisNormOneLocalTestDecay : HarrisNormOneLocalTestDecayStatement D C := by
  intro μ hμ F hF T s y₀ l hT hs hl
  let : μ.IsHaarMeasure := hμ
  by_contra hn
  let v (j : ℕ) : ℂ := l⁻¹ * (s (T j) : ℂ)
  have hr : Tendsto (fun p : ℕ × G₁ => (v p.1 * F (T p.1) p.2).re)
      (atTop ×ˢ 𝓝 y₀) (𝓝 1) := by
    have h := Complex.continuous_re.continuousAt.tendsto.comp (hl.const_mul l⁻¹)
    change Tendsto (fun p : ℕ × G₁ => (l⁻¹ * ((s (T p.1) : ℂ) * F (T p.1) p.2)).re)
      (atTop ×ˢ 𝓝 y₀) (𝓝 ((l⁻¹ * l).re)) at h
    simpa only [v, ← mul_assoc, inv_mul_cancel₀ hn, Complex.one_re] using h
  have hpos : ∀ᶠ p : ℕ × G₁ in atTop ×ˢ 𝓝 y₀, 1 / 2 < (v p.1 * F (T p.1) p.2).re :=
    hr.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.mp hpos
  obtain ⟨b, hb, hbs, hbc, hB, hnonneg, hby⟩ := exists_normOne_smoothBump D C y₀ hQ
  let f : Test := ⟨fun y => (b y : ℂ), (isSmoothOnNormOne_iff_contMDiff D C _).mp hbs,
    hbc.comp_left Complex.ofReal_zero⟩
  obtain ⟨B, hbound⟩ := hF f
  have hbint : Integrable b μ := hb.integrable_of_hasCompactSupport hbc
  have hbpos : 0 < ∫ y, b y ∂μ :=
    integral_pos_of_integrable_nonneg_nonzero (x := y₀) hb hbint hnonneg (by simp [hby])
  have hle : ∀ᶠ j in atTop, (1 / 2) * (∫ y, b y ∂μ) ≤ ‖v j‖ * B := by
    filter_upwards [hP, hT.eventually_ge_atTop 0] with j hj ht
    let g (y : G₁) : ℂ := (f : G₁ → ℂ) y * F (T j) y
    have hg : Integrable g μ := (hbound (T j) ht).1
    let q (y : G₁) : ℂ := v j * g y
    have hq : Integrable q μ := hg.const_mul _
    have hqr (y : G₁) : (q y).re = b y * (v j * F (T j) y).re := by
      change (v j * ((b y : ℂ) * F (T j) y)).re = _
      rw [mul_left_comm (v j), Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero]
    have hp (y : G₁) : (1 / 2) * b y ≤ (q y).re := by
      rw [hqr, mul_comm (1 / 2 : ℝ)]
      by_cases hy : b y = 0
      · simp [hy]
      · exact mul_le_mul_of_nonneg_left (hPQ hj (hB (subset_tsupport _ hy))).le (hnonneg y)
    have hint := integral_mono (hbint.const_mul (1 / 2)) hq.re hp
    rw [integral_const_mul, integral_re hq] at hint
    change (1 / 2) * (∫ y, b y ∂μ) ≤ (∫ y, q y ∂μ).re at hint
    rw [show (∫ y, q y ∂μ) = v j * ∫ y, g y ∂μ from integral_const_mul _ _] at hint
    refine hint.trans ((Complex.re_le_norm _).trans ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hbound (T j) ht).2 (norm_nonneg _)
  have hv : Tendsto (fun j => ‖v j‖ * B) atTop (𝓝 0) := by
    have h := (Complex.continuous_ofReal.continuousAt.tendsto.comp (hs.comp hT)).const_mul l⁻¹
    simpa only [Function.comp_apply, Complex.ofReal_zero, mul_zero, _root_.norm_zero, zero_mul, v] using
      h.norm.mul_const B
  exact (not_le_of_gt (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) hbpos)) (ge_of_tendsto hv hle)

end Langlands.Shimura.KottwitzReal
