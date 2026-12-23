import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSplitContinuation
import Langlands.Endoscopy.SL2JacquetProof
import Batteries.Tactic.OpenPrivate

/-! # Decay of archimedean split sections and a height moment -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.RootFourier

open Langlands.GroupScheme.SplitExistence MeasureTheory Filter Asymptotics Bornology SL2
open scoped _root_.Topology

open private PowerKernel.power_tail from Langlands.Endoscopy.GenericIntertwining.ArchimedeanPower

namespace Split

variable {F : Type*} [NontriviallyNormedField F] {f : G F → ℂ} {a : ℝ}

/-- The real exponent of the whole upper triangular multiplier, including the half modulus. -/
def UpperNorm (a : ℝ) (f : G F → ℂ) : Prop :=
  ∀ (x : Fˣ) (y : F) (g : G F), ‖f ((upper x y).val * g)‖ = ‖(x : F)‖ ^ a * ‖f g‖

theorem UpperLaw.upperNorm {m : ℕ} {χ : Fˣ → ℂˣ} {s : ℂ} (h : UpperLaw m χ s f)
    (hn : ∀ x : Fˣ, ‖(χ x : ℂ) * (‖(x : F)‖ : ℂ) ^ ((m : ℂ) * (s + 1))‖ = ‖(x : F)‖ ^ a) :
    UpperNorm a f := by
  intro x y g
  rw [h, norm_mul, hn]

theorem continuous_lower : Continuous (fun x : F => (sl2Lower x : G F)) := by
  refine _root_.Topology.IsInducing.subtypeVal.continuous_iff.mpr (continuous_matrix fun i j => ?_)
  fin_cases i <;> fin_cases j <;> simp [sl2Lower] <;> fun_prop

theorem UpperNorm.chart_mul (h : UpperNorm a f) {x : F} (hx : x ≠ 0) (g : G F) :
    ‖f (chart x * g)‖ = ‖x‖ ^ (-a) * ‖f (sl2Lower x⁻¹ * g)‖ := by
  rw [chart_eq_lower x hx, mul_assoc]
  have he := h (Units.mk0 x hx)⁻¹ (-x) (sl2Lower x⁻¹ * g)
  rw [Units.val_inv_eq_inv_val, Units.val_mk0, norm_inv, Real.inv_rpow (norm_nonneg _),
    ← Real.rpow_neg (norm_nonneg _)] at he
  exact he

theorem UpperNorm.decay (h : UpperNorm a f) (hf : Continuous f) :
    (f ∘ chart) =O[cobounded F] (fun x => ‖x‖ ^ (-a)) := by
  have ht := ((hf.comp continuous_lower).norm.tendsto 0).comp
    (tendsto_inv₀_cobounded (α := F))
  refine isBigO_iff.mpr ⟨‖f (sl2Lower 0)‖ + 1, ?_⟩
  filter_upwards [eventually_ne_cobounded (0 : F), ht.eventually
    (gt_mem_nhds (lt_add_one _))] with x hx hb
  have he := h.chart_mul hx 1
  rw [mul_one, mul_one] at he
  rw [Function.comp_apply, he, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), mul_comm]
  exact mul_le_mul_of_nonneg_right (le_of_lt hb) (Real.rpow_nonneg (norm_nonneg _) _)

/-- The logarithm of the squared Euclidean length of the bottom row of the chart. -/
def height (x : F) : ℝ := Real.log (1 + ‖x‖ ^ 2)

theorem continuous_height : Continuous (height : F → ℝ) :=
  (continuous_const.add (continuous_norm.pow 2)).log fun x =>
    show 1 + ‖x‖ ^ 2 ≠ 0 by positivity

theorem height_nonneg (x : F) : 0 ≤ height x :=
  Real.log_nonneg (le_add_of_nonneg_right (sq_nonneg _))

private theorem log_bound {r s t : ℝ} (hr : 0 < r) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : s ≤ r + t) (htr : t ≤ r) :
    Real.log (1 + s ^ 2) - Real.log (1 + r ^ 2) ≤ 3 * t / r := by
  rw [← Real.log_div (by positivity) (by positivity)]
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
  have h : s ^ 2 - r ^ 2 ≤ 3 * t * r := by
    nlinarith [pow_le_pow_left₀ hs hst 2]
  rw [div_sub_one (by positivity : (1 + r ^ 2) ≠ 0), add_sub_add_left_eq_sub]
  rw [div_le_div_iff₀ (by positivity) hr]
  nlinarith [mul_le_mul_of_nonneg_right h hr.le]

theorem height_sub_bound {x t : F} (hx : x ≠ 0) (ht : 2 * ‖t‖ ≤ ‖x‖) :
    |height (x - t) - height x| ≤ 6 * ‖t‖ / ‖x‖ := by
  have hp := norm_pos_iff.mpr hx
  have hu := norm_nonneg t
  have hl : ‖x‖ ≤ ‖x - t‖ + ‖t‖ := by simpa using norm_add_le (x - t) t
  have hq : 0 < ‖x - t‖ := by linarith
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · exact (log_bound hp (norm_nonneg _) hu (norm_sub_le x t) (by linarith)).trans
      (div_le_div_of_nonneg_right (by linarith) hp.le)
  · refine (log_bound hq hp.le hu hl (by linarith)).trans ?_
    rw [div_le_div_iff₀ hq hp]
    nlinarith [mul_le_mul_of_nonneg_left (show ‖x‖ ≤ 2 * ‖x - t‖ by linarith) hu]

variable [NormedSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  (μ : Measure F) [μ.IsAddHaarMeasure]

theorem UpperNorm.integrable (h : UpperNorm a f) (hf : Continuous f)
    (ha : (Module.finrank ℝ F : ℝ) < a) : Integrable (f ∘ chart) μ := by
  refine (hf.comp continuous_chart).locallyIntegrable.integrable_of_isBigO_cocompact
    (g := fun x => ‖x‖ ^ (-a)) ?_ (PowerKernel.power_tail μ (neg_lt_neg ha))
  rw [← Metric.cobounded_eq_cocompact]
  exact h.decay hf

theorem UpperNorm.moment (h : UpperNorm a f) (hf : Continuous f)
    (ha : (Module.finrank ℝ F : ℝ) - 1 < a) (t : F) :
    Integrable (fun x => |height x - height (x + t)| * ‖f (chart (x + t))‖) μ := by
  let g := fun x : F => |height (x - t) - height x| * ‖f (chart x)‖
  have hg : Continuous g :=
    ((continuous_height.comp (continuous_id.sub continuous_const)).sub continuous_height).abs.mul
      (hf.comp continuous_chart).norm
  have ho : g =O[cocompact F] (fun x => ‖x‖ ^ (-a - 1)) := by
    obtain ⟨C, hC⟩ := isBigO_iff.mp (h.decay hf)
    rw [← Metric.cobounded_eq_cocompact]
    refine isBigO_iff.mpr ⟨6 * ‖t‖ * C, ?_⟩
    filter_upwards [eventually_ne_cobounded (0 : F), hC,
      tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop (2 * ‖t‖))] with x hx hb ht
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] at hb
    change ‖|height (x - t) - height x| * ‖f (chart x)‖‖ ≤ _
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ |height (x - t) - height x| * ‖f (chart x)‖),
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      Real.rpow_sub_one (norm_ne_zero_iff.mpr hx)]
    calc
      _ ≤ 6 * ‖t‖ / ‖x‖ * (C * ‖x‖ ^ (-a)) :=
        mul_le_mul (height_sub_bound hx ht) hb (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hi := hg.locallyIntegrable.integrable_of_isBigO_cocompact ho
    (PowerKernel.power_tail μ (by linarith))
  simpa only [g, add_sub_cancel_right] using hi.comp_add_right t

end Split

open Langlands.LocalFactor Archimedean Complex

theorem RealRoot.upperNorm (d : RealCharacterData) {s : ℂ} {f : G ℝ → ℂ}
    (hl : Split.UpperLaw 1 d.character s f) :
    Split.UpperNorm ((s + d.exponent).re + 1) f := by
  refine hl.upperNorm fun x => ?_
  have h := (RealRoot.power d.parity (s + 2 + d.exponent)).norm x x.ne_zero
  rw [RealRoot.kernel_character d (s + 2) x, show s + 2 - 1 = s + 1 by ring,
    show (s + 2 + d.exponent).re - 1 = (s + d.exponent).re + 1 by simp; ring] at h
  simpa only [Real.norm_eq_abs, Nat.cast_one, one_mul] using h

theorem ComplexRoot.upperNorm (d : ComplexCharacterData) {s : ℂ} {f : G ℂ → ℂ}
    (hl : Split.UpperLaw 2 d.character s f) :
    Split.UpperNorm (2 * (s + d.exponent).re + 2) f := by
  refine hl.upperNorm fun x => ?_
  have h := (ComplexRoot.power d.weight (s + 2 + d.exponent)).norm x x.ne_zero
  rw [ComplexRoot.kernel_character d (s + 2) x, show s + 2 - 1 = s + 1 by ring,
    show 2 * (s + 2 + d.exponent).re - 2 = 2 * (s + d.exponent).re + 2 by simp; ring] at h
  simpa only [Nat.cast_ofNat] using h

end Langlands.Endoscopy.GenericIntertwining.RootFourier
