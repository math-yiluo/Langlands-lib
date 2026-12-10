import Langlands.Analysis.LeadingExponentialPolynomial
import Langlands.Shimura.PEL.HarrisNormOneLocalTestDecay

/-! # Exponents detected by translated smooth tests -/

noncomputable section

open NumberField Algebra MeasureTheory MeasureTheory.Measure Filter Set
open Langlands.Analysis
open scoped Classical Manifold Matrix.Norms.Operator Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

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

local notation "G₁" => ↥(normOne D.rationalInvolution)
local notation "𝔧" => normOneMatrixLie D C
local notation "I₁" => 𝓘(ℝ, ↥𝔧)
local notation "Test" => ManifoldTestFunction I₁ G₁

private local instance : ChartedSpace ↥𝔧 G₁ := normOneChartedSpace D C

/-- Split exponents of a profile are nonpositive when the profile is locally
a nonvanishing multiple of a family with sufficiently fast test decay. -/
def HarrisNormOneTestExponentsStatement : Prop :=
  ∀ (μ : Measure G₁), μ.IsHaarMeasure →
    ∀ (F : ℝ → G₁ → ℂ) (β : ℝ), 0 < β →
      (∀ s : ℝ, 0 < s → s < β → ∀ f : Test, ∃ B : ℝ, ∀ t : ℝ, 0 ≤ t →
          Integrable (fun y => (f : G₁ → ℂ) y * F t y) μ ∧
          ‖∫ y, (f : G₁ → ℂ) y * F t y ∂μ‖ ≤ B * Real.exp (-s * t)) →
      ∀ {V ι : Type*} [TopologicalSpace V] [Fintype ι] (U : Set V)
        (profile : ℝ → V → ℂ) (z : ι → ℂ) (d : ι → ℕ) (c : ι → V → ℂ),
        IsOpen U → Function.Injective (fun i => (z i, d i)) → (∀ i, Continuous (c i)) →
        (∀ (t : ℝ), 0 < t → ∀ x ∈ U, profile t x =
          ∑ i, c i x * (t : ℂ) ^ d i * Complex.exp (z i * (t : ℂ))) →
        (∀ x₀ ∈ U, ∃ (y₀ : G₁) (shift : ℝ × G₁ → ℝ × V)
            (b : ℝ × G₁ → ℂ) (b₀ : ℂ),
          Tendsto shift (atTop ×ˢ 𝓝 y₀) (𝓝 (0, x₀)) ∧ b₀ ≠ 0 ∧
          Tendsto b (atTop ×ˢ 𝓝 y₀) (𝓝 b₀) ∧
          ∀ᶠ p in atTop ×ˢ 𝓝 y₀, profile (p.1 + (shift p).1) (shift p).2 =
            (Real.exp (β * p.1) : ℂ) * b p * F p.1 p.2) →
        ∀ i x, x ∈ U → 0 < (z i).re → c i x = 0

theorem harrisNormOneTestExponents : HarrisNormOneTestExponentsStatement D C := by
  intro μ hμ F β hβ hdecay V ι _ _ U profile z d c hU hinj hc hprofile hlocal i x hx hiz
  by_contra hix
  obtain ⟨α, k, x₀, T, l, hα, hx₀, hT, hl₀, hl⟩ :=
    leadingExponentialPolynomial U z d c hU hinj hc ⟨i, x, hx, hiz, hix⟩
  obtain ⟨y₀, shift, b, b₀, hshift, hb₀, hb, heq⟩ := hlocal x₀ hx₀
  let ε := min (α / 2) (β / 2)
  let s := β - ε
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hs : 0 < s := sub_pos.mpr ((min_le_right _ _).trans_lt (by linarith))
  have hsβ : s < β := sub_lt_self _ hε
  have hαε : 0 < α - ε := sub_pos.mpr ((min_le_left _ _).trans_lt (by linarith))
  let Fs (t : ℝ) (y : G₁) : ℂ := (Real.exp (s * t) : ℂ) * F t y
  have hFs (f : Test) : ∃ B : ℝ, ∀ t : ℝ, 0 ≤ t →
      Integrable (fun y => (f : G₁ → ℂ) y * Fs t y) μ ∧
      ‖∫ y, (f : G₁ → ℂ) y * Fs t y ∂μ‖ ≤ B := by
    obtain ⟨B, hB⟩ := hdecay s hs hsβ f
    refine ⟨B, fun t ht => ?_⟩
    have hproduct (y : G₁) : (f : G₁ → ℂ) y * Fs t y =
        (Real.exp (s * t) : ℂ) * ((f : G₁ → ℂ) y * F t y) := mul_left_comm _ _ _
    simp only [hproduct]
    refine ⟨(hB t ht).1.const_mul _, ?_⟩
    rw [integral_const_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    refine (mul_le_mul_of_nonneg_left (hB t ht).2 (Real.exp_nonneg _)).trans_eq ?_
    rw [mul_left_comm, ← Real.exp_add, show s * t + -s * t = 0 by ring, Real.exp_zero, mul_one]
  let L : Filter (ℕ × G₁) := atTop ×ˢ 𝓝 y₀
  let q (p : ℕ × G₁) : ℝ × G₁ := (T p.1, p.2)
  have hq : Tendsto q L (atTop ×ˢ 𝓝 y₀) := hT.prodMap tendsto_id
  have hu := hshift.comp hq
  have ht : Tendsto (fun p : ℕ × G₁ => T p.1 + (shift (q p)).1) L atTop :=
    (hT.comp tendsto_fst).atTop_add (continuous_fst.continuousAt.tendsto.comp hu)
  have hphase : ∀ᶠ p in L, (shift (q p)).2 ∈ U :=
    (continuous_snd.continuousAt.tendsto.comp hu).eventually (hU.mem_nhds hx₀)
  have hp : Tendsto
      (fun p : ℕ × G₁ => (exponentialPolynomialScale α k (T p.1) : ℂ) *
        profile (T p.1 + (shift (q p)).1) (shift (q p)).2) L (𝓝 l) := by
    have hmap : Tendsto (fun p : ℕ × G₁ => (p.1, shift (q p))) L (atTop ×ˢ 𝓝 (0, x₀)) :=
      tendsto_fst.prodMk hu
    refine (hl.comp hmap).congr' ?_
    filter_upwards [ht.eventually_gt_atTop 0, hphase] with p hp hx
    simp only [Function.comp_apply, hprofile _ hp _ hx]
  have hscale (t : ℝ) :
      (exponentialPolynomialScale (α - ε) k t : ℂ) * (Real.exp (s * t) : ℂ) =
        (exponentialPolynomialScale α k t : ℂ) * (Real.exp (β * t) : ℂ) := by
    simp only [exponentialPolynomialScale, ← Complex.ofReal_mul, mul_assoc, ← Real.exp_add]
    have hargs : -(α - ε) * t + s * t = -α * t + β * t := by dsimp [s]; ring
    rw [hargs]
  have hbl := hb.comp hq
  have hlimit : Tendsto
      (fun p : ℕ × G₁ => (exponentialPolynomialScale (α - ε) k (T p.1) : ℂ) * Fs (T p.1) p.2)
      L (𝓝 (l / b₀)) := by
    refine (hp.div hbl hb₀).congr' ?_
    filter_upwards [hq.eventually heq, hbl.eventually_ne hb₀] with p h₁ h₂
    symm
    change (exponentialPolynomialScale (α - ε) k (T p.1) : ℂ) * Fs (T p.1) p.2 =
      ((exponentialPolynomialScale α k (T p.1) : ℂ) *
        profile (T p.1 + (shift (q p)).1) (shift (q p)).2) / b (q p)
    rw [eq_div_iff (show b (q p) ≠ 0 from h₂)]
    change profile (T p.1 + (shift (q p)).1) (shift (q p)).2 =
      (Real.exp (β * T p.1) : ℂ) * b (q p) * F (T p.1) p.2 at h₁
    rw [h₁]
    dsimp only [Fs]
    rw [← mul_assoc, hscale]
    ring
  exact div_ne_zero hl₀ hb₀ (harrisNormOneLocalTestDecay D C μ hμ Fs hFs
    T (exponentialPolynomialScale (α - ε) k) y₀ (l / b₀) hT
    (tendsto_exponentialPolynomialScale hαε k) hlimit)

end Langlands.Shimura.KottwitzReal
