import Langlands.Analysis.L2BochnerRepresentative
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Strong second derivatives from scalar representatives -/

noncomputable section
set_option autoImplicit false
open Filter MeasureTheory
open scoped Topology ContDiff

namespace Langlands.Analysis

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Measurability of a time derivative on each slice, by difference quotients. -/
theorem measurable_timeDerivative {f : ℝ → X → ℂ} (hm : ∀ t, Measurable (f t))
    (hf : ∀ x, Differentiable ℝ (fun t => f t x)) (t : ℝ) :
    Measurable (fun x => deriv (fun s => f s x) t) := by
  let a (n : ℕ) := 1 / ((n : ℝ) + 1)
  have ha : Tendsto a atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall (fun n => show 0 < a n by unfold a; positivity)⟩
  refine measurable_of_tendsto_metrizable (f := fun n x => (a n)⁻¹ • (f (t + a n) x - f t x))
    (fun n => ((hm (t + a n)).sub (hm t)).const_smul (a n)⁻¹) ?_
  rw [tendsto_pi_nhds]
  exact fun x => (hf x t).hasDerivAt.tendsto_slope_zero_right.comp ha

/-- The primitive based at zero of an `L²`-valued path. -/
def l2Primitive (B : ℝ → Lp ℂ 2 μ) (t : ℝ) : Lp ℂ 2 μ := ∫ s in (0 : ℝ)..t, B s

variable [SigmaFinite μ] {A B : ℝ → Lp ℂ 2 μ}

omit [SigmaFinite μ] in
theorem hasDerivAt_l2Primitive (hB : Continuous B) (t : ℝ) :
    HasDerivAt (l2Primitive B) (B t) t :=
  intervalIntegral.integral_hasDerivAt_right (hB.intervalIntegrable _ _)
    hB.aestronglyMeasurable.stronglyMeasurableAtFilter hB.continuousAt

theorem l2Primitive_ae_sub (hB : Continuous B) {f g : ℝ → X → ℂ}
    (hg : ∀ t, Measurable (g t)) (hc : ∀ x, Continuous (fun t => g t x))
    (hd : ∀ x t, HasDerivAt (fun s => f s x) (g t x) t)
    (hr : ∀ t, (B t : X → ℂ) =ᵐ[μ] g t) (t : ℝ) :
    (l2Primitive B t : X → ℂ) =ᵐ[μ] fun x => f t x - f 0 x := by
  have hm := measurable_uncurry_of_continuous_of_measurable hc hg
  have he (a b : ℝ) : ((∫ s in Set.Ioc a b, B s : Lp ℂ 2 μ) : X → ℂ) =ᵐ[μ]
      fun x => ∫ s in Set.Ioc a b, g s x :=
    coeFn_integral_l2_ae_eq (f := Function.uncurry g) (hB.intervalIntegrable a b).1
      hm.aestronglyMeasurable (Eventually.of_forall hr)
  unfold l2Primitive intervalIntegral
  refine (Lp.coeFn_sub _ _).trans ?_
  filter_upwards [he 0 t, he t 0] with x hx hy
  rw [Pi.sub_apply, hx, hy]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd x s)
    ((hc x).intervalIntegrable _ _)

/-- A continuous `L²` representative of the pointwise second derivative of a family
of `C²` functions is its strong second derivative. The first derivative is recovered
from the endpoints and a double primitive. -/
theorem exists_hasDerivAt_l2_of_second {f : ℝ → X → ℂ} (hm : ∀ t, Measurable (f t))
    (hc : ∀ x, ContDiff ℝ 2 (fun t => f t x))
    (hA : ∀ t, (A t : X → ℂ) =ᵐ[μ] f t)
    (hB : Continuous B) (hr : ∀ t, (B t : X → ℂ) =ᵐ[μ] fun x =>
      deriv (deriv (fun s => f s x)) t) :
    ∃ G : ℝ → Lp ℂ 2 μ, (∀ t, HasDerivAt A (G t) t) ∧ ∀ t, HasDerivAt G (B t) t := by
  let g (t : ℝ) (x : X) := deriv (fun s => f s x) t
  let b (t : ℝ) (x : X) := deriv (fun s => g s x) t
  have df (x : X) := (hc x).differentiable (by decide)
  have cg (x : X) : ContDiff ℝ 1 (fun t => g t x) := (contDiff_succ_iff_deriv (n := 1) |>.mp (hc x)).2.2
  have dg (x : X) := (cg x).differentiable one_ne_zero
  have cb (x : X) : Continuous (fun t => b t x) := (cg x).continuous_deriv le_rfl
  have mg : ∀ t, Measurable (g t) := measurable_timeDerivative hm df
  have mb : ∀ t, Measurable (b t) := measurable_timeDerivative mg dg
  have h₁ := l2Primitive_ae_sub (f := g) hB mb cb (fun x t => (dg x t).hasDerivAt) hr
  have hC : Continuous (l2Primitive B) :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_l2Primitive hB t).continuousAt
  have h₂ (t : ℝ) : (l2Primitive (l2Primitive B) t : X → ℂ) =ᵐ[μ]
      fun x => f t x - t • g 0 x - f 0 x := by
    have hh (x : X) (s : ℝ) : HasDerivAt (fun r => f r x - r • g 0 x) (g s x - g 0 x) s := by
      simpa only [one_smul, g, Pi.sub_def] using
        ((df x s).hasDerivAt.sub ((hasDerivAt_id' s).smul_const (g 0 x)))
    simpa only [zero_smul, sub_zero] using l2Primitive_ae_sub
      (f := fun s x => f s x - s • g 0 x) (g := fun s x => g s x - g 0 x)
      hC (fun s => (mg s).sub (mg 0)) (fun x => (cg x).continuous.sub continuous_const) hh h₁ t
  let v := A 1 - A 0 - l2Primitive (l2Primitive B) 1
  have hv : (v : X → ℂ) =ᵐ[μ] g 0 := by
    refine (Lp.coeFn_sub _ _).trans ?_
    filter_upwards [Lp.coeFn_sub (A 1) (A 0), hA 1, hA 0, h₂ 1] with x hx h1 h0 h2
    simp only [Pi.sub_apply, hx, h1, h0, h2, one_smul]
    abel
  have hEq : A = fun t => A 0 + t • v + l2Primitive (l2Primitive B) t := by
    funext t
    apply Lp.ext
    refine (hA t).trans (EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm)
    filter_upwards [Lp.coeFn_add (A 0) (t • v), Lp.coeFn_smul t v, hv, hA 0, h₂ t]
      with x hx ht hvx h0 h2
    simp only [Pi.add_apply, hx, ht, Pi.smul_apply, hvx, h0, h2]
    abel
  refine ⟨fun t => v + l2Primitive B t, fun t => ?_, fun t =>
    (hasDerivAt_l2Primitive hB t).const_add v⟩
  rw [hEq]
  simpa only [one_smul, Pi.add_def] using (((hasDerivAt_id' t).smul_const v).const_add (A 0)).add
    (hasDerivAt_l2Primitive hC t)

end Langlands.Analysis
