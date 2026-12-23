import Langlands.Endoscopy.GenericIntertwining.ArchimedeanBoundary
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSplitComparison

/-! # Identifying the translated target with a continued Jacquet value -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.RootFourier.Split

open Langlands.HarmonicAnalysis MeasureTheory SL2 Complex Filter
open scoped _root_.Topology

variable {F : Type*} [NontriviallyNormedField F] [MeasurableSpace F]

/-- The Jacquet integral in a direction that damps the chart by `exp (-z H)`. -/
def damped (ψ : UnitaryAdditiveCharacter F) (g : G F → ℂ) (H : F → ℝ) (z : ℂ) (x : F) : ℂ :=
  exp (-z * (H x : ℂ)) * (g (chart x) * ψ.complex (-x))

/-- Continuation specified by agreement on a germ of absolute convergence. -/
structure Continuation (ψ : UnitaryAdditiveCharacter F) (μ : AdditiveHaarMeasure F)
    (g : G F → ℂ) (H : F → ℝ) (J : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ J {z : ℂ | 0 < z.re}
  boundary : ContinuousWithinAt J {z : ℂ | 0 < z.re} 0
  agree : ∃ p : ℂ, 0 < p.re ∧ ∀ᶠ z in 𝓝 p,
    Integrable (damped ψ g H z) μ.measure ∧ J z = ∫ x, damped ψ g H z x ∂μ.measure

variable [BorelSpace F] {ψ : UnitaryAdditiveCharacter F} {μ : AdditiveHaarMeasure F}
  {g f : G F → ℂ} {H : F → ℝ} {J : ℂ → ℂ} {t : F}

theorem Continuation.translate (h : Continuation ψ μ g H J) (hg : Measurable (g ∘ chart))
    (hH : Measurable H) (hp : ∀ x, 0 ≤ H x)
    (hd : Integrable (SL2.difference t g ∘ chart) μ.measure)
    (hm : Integrable (fun x => |H x - H (x + t)| * ‖g (chart (x + t))‖) μ.measure) :
    (1 - ψ.complex t) * J 0 = omega ψ μ (SL2.difference t g) := by
  let A := fun x : F => g (chart x) * ψ.complex (-x)
  let B := fun x : F => g (chart (x + t)) * ψ.complex (-x)
  let L := fun x : F => H (x + t)
  have hψ : Measurable (fun x => ψ.complex (-x)) := (ψ.continuous_complex.comp continuous_neg).measurable
  have hA : Measurable A := hg.mul hψ
  have hB : Measurable B := (hg.comp (measurable_id.add_const t)).mul hψ
  have he (x : F) : A x - B x = SL2.difference t g (chart x) * ψ.complex (-x) := by
    simp only [A, B, SL2.difference, chart_mul_upper, sub_mul]
  have hb : DifferenceBounds μ.measure A B H L := by
    refine ⟨hA, hB, hH, hH.comp (measurable_id.add_const t), hp, fun x => hp _, ?_, ?_⟩
    · refine hd.mono (hA.sub hB).aestronglyMeasurable (.of_forall fun x => ?_)
      simp only [he, norm_mul, ψ.norm_complex, mul_one, Function.comp_apply, le_refl]
    · simpa only [B, L, norm_mul, ψ.norm_complex, mul_one] using hm
  obtain ⟨p, hp', heq⟩ := h.agree
  have hhol : AnalyticOnNhd ℂ (fun z => (1 - ψ.complex t) * J z) {z : ℂ | 0 < z.re} :=
    analyticOnNhd_const.mul h.analytic
  have hc : ContinuousWithinAt (fun z => (1 - ψ.complex t) * J z) {z : ℂ | 0 < z.re} 0 :=
    continuousWithinAt_const.mul h.boundary
  unfold omega
  simp_rw [← he]
  refine hb.boundary hhol hc hp' ?_
  filter_upwards [heq] with z hz
  have hs (x : F) : DifferenceBounds.integrand A B H L z x =
      damped ψ g H z x - ψ.complex t * damped ψ g H z (x + t) := by
    have hc' : ψ.complex (-x) = ψ.complex t * ψ.complex (-(x + t)) := by
      rw [← AddChar.map_add_eq_mul, show t + -(x + t) = -x by abel]
    simp only [DifferenceBounds.integrand, A, B, L, damped, hc']
    ring
  simp_rw [hs]
  rw [hz.2, integral_sub hz.1 ((hz.1.comp_add_right t).const_mul _), integral_const_mul,
    integral_add_right_eq_self, sub_mul, one_mul]

/-- The target here is evaluated by continuation of ordinary Jacquet integrals. -/
theorem Comparison.continued {γ : ℂ} (h : Comparison ψ μ f γ)
    (hc : Continuation ψ μ (SL2.intertwine μ f) H J)
    (hg : Measurable (SL2.intertwine μ f ∘ chart)) (hH : Measurable H) (hp : ∀ x, 0 ≤ H x)
    (ht : ψ.complex t ≠ 1)
    (hm : Integrable (fun x => |H x - H (x + t)| *
      ‖SL2.intertwine μ f (chart (x + t))‖) μ.measure) : γ * J 0 = omega ψ μ f := by
  obtain ⟨hd, he⟩ := h.target t ht
  rw [← hc.translate hg hH hp hd hm, mul_div_cancel_left₀ _ (sub_ne_zero.mpr ht.symm)] at he
  exact he

end Langlands.Endoscopy.GenericIntertwining.RootFourier.Split
