import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! # Pointwise representatives of integrated weighted translations

Let `act : X → Gp → X` be jointly measurable on σ-finite measure spaces with
`x ↦ act x g` measure preserving for each `g`. Suppose the operators `π(g)` on `L²(X)` act almost
everywhere by `(π(g) φ)(x) = h(x, g) φ(act x g)` for a jointly measurable multiplier `h` bounded
where an integrable weight `f(g)` is nonzero. If `g ↦ f(g) • π(g) φ` is Bochner integrable, its
integral is represented almost everywhere by `x ↦ ∫ f(g) h(x, g) φ(act x g) dg`. -/

noncomputable section

open MeasureTheory
open scoped ENNReal

set_option autoImplicit false

namespace Langlands.Analysis

theorem weightedTranslationPointwise
    {X : Type*} [MeasurableSpace X] (μX : Measure X) [SigmaFinite μX]
    {Gp : Type*} [MeasurableSpace Gp] (μ : Measure Gp) [SigmaFinite μ]
    (act : X → Gp → X) (hact : Measurable (fun p : X × Gp => act p.1 p.2))
    (hpres : ∀ g, MeasurePreserving (fun x => act x g) μX μX)
    (π : Gp → (Lp ℂ 2 μX →L[ℂ] Lp ℂ 2 μX))
    (h : X → Gp → ℂ) (hh : Measurable (fun p : X × Gp => h p.1 p.2))
    (f : Gp → ℂ) (hfm : Measurable f) (hf : Integrable f μ) (C : ℝ)
    (hC : ∀ x g, f g ≠ 0 → ‖h x g‖ ≤ C)
    (hcompat : ∀ (g : Gp) (φ : Lp ℂ 2 μX),
      (π g φ : X → ℂ) =ᵐ[μX] fun x => h x g * φ (act x g))
    (φ : Lp ℂ 2 μX) (hint : Integrable (fun g => f g • π g φ) μ) :
    ((∫ g, f g • π g φ ∂μ : Lp ℂ 2 μX) : X → ℂ) =ᵐ[μX]
      fun x => ∫ g, f g * (h x g * φ (act x g)) ∂μ := by
  set C' := max C 0 with hC'
  have hC'0 : 0 ≤ C' := le_max_right _ _
  have hφsm : StronglyMeasurable (φ : X → ℂ) := Lp.stronglyMeasurable φ
  have hfsm : StronglyMeasurable f := hfm.stronglyMeasurable
  have hactg : ∀ g, Measurable (fun x => act x g) := fun g =>
    hact.comp (measurable_id.prodMk measurable_const)
  set Φ : X × Gp → ℂ := fun p => f p.2 * (h p.1 p.2 * φ (act p.1 p.2)) with hΦdef
  have hΦsm : StronglyMeasurable Φ :=
    (hfsm.comp_measurable measurable_snd).mul (hh.stronglyMeasurable.mul (hφsm.comp_measurable hact))
  have hΦen : Measurable (fun p : X × Gp => ‖Φ p‖ₑ) := hΦsm.measurable.enorm
  have hΦle : ∀ p : X × Gp, ‖Φ p‖ₑ ≤ ENNReal.ofReal C' * (‖f p.2‖ₑ * ‖φ (act p.1 p.2)‖ₑ) := by
    intro p
    simp only [hΦdef, enorm_mul]
    by_cases hf0 : f p.2 = 0
    · simp [hf0]
    · have hhb : ‖h p.1 p.2‖ₑ ≤ ENNReal.ofReal C' := by
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal ((hC p.1 p.2 hf0).trans (le_max_left _ _))
      calc ‖f p.2‖ₑ * (‖h p.1 p.2‖ₑ * ‖φ (act p.1 p.2)‖ₑ)
          ≤ ‖f p.2‖ₑ * (ENNReal.ofReal C' * ‖φ (act p.1 p.2)‖ₑ) := by gcongr
        _ = ENNReal.ofReal C' * (‖f p.2‖ₑ * ‖φ (act p.1 p.2)‖ₑ) := by ring
  have key : ∀ (B : Set X), MeasurableSet B → μX B < ∞ → ∀ g : Gp,
      ∫⁻ x in B, ‖φ (act x g)‖ₑ ∂μX ≤ μX B ^ (1 / 2 : ℝ) * eLpNorm φ 2 μX := by
    intro B hB hBfin g
    have hmeas : AEStronglyMeasurable (fun x => φ (act x g)) (μX.restrict B) :=
      (hφsm.comp_measurable (hactg g)).aestronglyMeasurable
    have hexp : (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) = (1 / 2 : ℝ) := by
      norm_num
    have hpres2 : eLpNorm (fun x => φ (act x g)) 2 μX = eLpNorm φ 2 μX :=
      eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable φ) (hpres g)
    rw [← eLpNorm_one_eq_lintegral_enorm hmeas]
    calc eLpNorm (fun x => φ (act x g)) 1 (μX.restrict B)
        ≤ eLpNorm (fun x => φ (act x g)) 2 (μX.restrict B) *
            (μX.restrict B) Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) :=
          eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num) hmeas
      _ = eLpNorm (fun x => φ (act x g)) 2 (μX.restrict B) * μX B ^ (1 / 2 : ℝ) := by
          rw [Measure.restrict_apply_univ, hexp]
      _ ≤ eLpNorm (fun x => φ (act x g)) 2 μX * μX B ^ (1 / 2 : ℝ) := by
          gcongr
          exact Measure.restrict_le_self
      _ = μX B ^ (1 / 2 : ℝ) * eLpNorm φ 2 μX := by
          rw [mul_comm, hpres2]
  have hfin : ∀ (B : Set X), MeasurableSet B → μX B < ∞ →
      ENNReal.ofReal C' * (μX B ^ (1 / 2 : ℝ) * eLpNorm φ 2 μX * ∫⁻ g, ‖f g‖ₑ ∂μ) < ∞ := by
    intro B _ hBfin
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top ?_ (Lp.eLpNorm_lt_top φ)) hf.2)
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hBfin.ne
  have dbl : ∀ (B : Set X), MeasurableSet B → μX B < ∞ →
      ∫⁻ x in B, ∫⁻ g, ‖Φ (x, g)‖ₑ ∂μ ∂μX ≤
        ENNReal.ofReal C' * (μX B ^ (1 / 2 : ℝ) * eLpNorm φ 2 μX * ∫⁻ g, ‖f g‖ₑ ∂μ) := by
    intro B hB hBfin
    rw [lintegral_lintegral_swap (f := fun x g => ‖Φ (x, g)‖ₑ) hΦen.aemeasurable]
    calc ∫⁻ g, ∫⁻ x in B, ‖Φ (x, g)‖ₑ ∂μX ∂μ
        ≤ ∫⁻ g, ∫⁻ x in B, ENNReal.ofReal C' * (‖f g‖ₑ * ‖φ (act x g)‖ₑ) ∂μX ∂μ := by
          gcongr with g x
          exact hΦle (x, g)
      _ = ∫⁻ g, ENNReal.ofReal C' * (‖f g‖ₑ * ∫⁻ x in B, ‖φ (act x g)‖ₑ ∂μX) ∂μ := by
          congr 1
          funext g
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ enorm_ne_top]
      _ ≤ ∫⁻ g, ENNReal.ofReal C' * (‖f g‖ₑ * (μX B ^ (1 / 2 : ℝ) * eLpNorm φ 2 μX)) ∂μ := by
          gcongr with g
          exact key B hB hBfin g
      _ = ENNReal.ofReal C' * (μX B ^ (1 / 2 : ℝ) * eLpNorm φ 2 μX * ∫⁻ g, ‖f g‖ₑ ∂μ) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_mul_const _ hfsm.measurable.enorm, mul_comm (∫⁻ g, ‖f g‖ₑ ∂μ)]
  have hΦint : ∀ (B : Set X), MeasurableSet B → μX B < ∞ →
      Integrable Φ ((μX.restrict B).prod μ) := by
    intro B hB hBfin
    refine ⟨hΦsm.aestronglyMeasurable, ?_⟩
    change ∫⁻ p, ‖Φ p‖ₑ ∂((μX.restrict B).prod μ) < ∞
    rw [lintegral_prod _ hΦen.aemeasurable]
    exact (dbl B hB hBfin).trans_lt (hfin B hB hBfin)
  have hFF : (fun x => ∫ g, f g * (h x g * φ (act x g)) ∂μ) = fun x => ∫ g, Φ (x, g) ∂μ := rfl
  rw [hFF]
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite ?_ ?_ ?_
  · intro s _ hμs
    exact integrableOn_Lp_of_measure_ne_top _ (by norm_num) hμs.ne
  · intro s hs hμs
    refine ⟨hΦsm.integral_prod_right'.aestronglyMeasurable, ?_⟩
    change ∫⁻ x in s, ‖∫ g, Φ (x, g) ∂μ‖ₑ ∂μX < ∞
    calc ∫⁻ x in s, ‖∫ g, Φ (x, g) ∂μ‖ₑ ∂μX
        ≤ ∫⁻ x in s, ∫⁻ g, ‖Φ (x, g)‖ₑ ∂μ ∂μX :=
          lintegral_mono (fun x => enorm_integral_le_lintegral_enorm _)
      _ < ∞ := (dbl s hs hμs).trans_lt (hfin s hs hμs)
  · intro s hs hμs
    have hslice : ∀ g : Gp, ∫ x in s, (π g φ : X → ℂ) x ∂μX =
        ∫ x in s, h x g * φ (act x g) ∂μX :=
      fun g => integral_congr_ae (ae_restrict_of_ae (hcompat g φ))
    calc ∫ x in s, (∫ g, f g • π g φ ∂μ : Lp ℂ 2 μX) x ∂μX
        = inner ℂ (indicatorConstLp 2 hs hμs.ne (1 : ℂ)) (∫ g, f g • π g φ ∂μ) :=
          (L2.inner_indicatorConstLp_one hs hμs.ne _).symm
      _ = ∫ g, inner ℂ (indicatorConstLp 2 hs hμs.ne (1 : ℂ)) (f g • π g φ) ∂μ :=
          (integral_inner hint _).symm
      _ = ∫ g, f g * ∫ x in s, h x g * φ (act x g) ∂μX ∂μ := by
          congr 1
          funext g
          rw [inner_smul_right, L2.inner_indicatorConstLp_one hs hμs.ne, hslice]
      _ = ∫ g, ∫ x in s, Φ (x, g) ∂μX ∂μ := by
          congr 1
          funext g
          simp only [hΦdef]
          rw [integral_const_mul]
      _ = ∫ x in s, ∫ g, Φ (x, g) ∂μ ∂μX :=
          (integral_integral_swap (f := fun x g => Φ (x, g)) (hΦint s hs hμs)).symm

end Langlands.Analysis
