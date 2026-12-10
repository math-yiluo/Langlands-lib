import Hironaka.Analytic.ConvSeries.Bridge
import Langlands.Analysis.ConvergentPowerSeries.Eval
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.Order.LeftRight

/-! # Polynomial approximation on a closed polydisc

One-variable Cauchy estimates along complex lines control the homogeneous Taylor terms uniformly
on a smaller closed polydisc. These terms are coordinate polynomials.
-/

open Filter Metric Set
open scoped ENNReal NNReal Topology

namespace Langlands.Analysis.SeveralComplex

open ConvergentPowerSeries (polydisc)

/-- A function analytic on a closed polydisc is a uniform limit of polynomials on a strictly
smaller concentric closed polydisc. Both polydiscs are centered at zero. -/
theorem exists_polynomials_tendstoUniformlyOn_polydisc {d : ℕ} {f : (Fin d → ℂ) → ℂ}
    {r R : Fin d → ℝ≥0} (hr : ∀ i, r i < R i) (hf : AnalyticOnNhd ℂ f (polydisc R)) :
    ∃ P : ℕ → MvPolynomial (Fin d) ℂ,
      TendstoUniformlyOn (fun n x => MvPolynomial.eval x (P n)) f atTop (polydisc r) := by
  have hnear : ∀ᶠ ρ : ℝ≥0 in 𝓝 (1 : ℝ≥0), ∀ i, ρ * r i < R i := by
    refine eventually_all.mpr fun i => ?_
    exact (continuous_id.mul continuous_const).continuousAt.eventually
      (gt_mem_nhds (show (1 : ℝ≥0) * r i < R i by simpa using hr i))
  obtain ⟨ρ, hρ, hρR⟩ := hnear.exists_gt
  have hρreal : 1 < (ρ : ℝ) := by exact_mod_cast hρ
  have hρpos : 0 < (ρ : ℝ) := zero_lt_one.trans hρreal
  have hcompact : IsCompact (polydisc R) := by
    convert isCompact_pi_infinite (fun i => isCompact_closedBall (0 : ℂ) (R i : ℝ)) using 1
    ext z
    simp [polydisc, mem_closedBall, ← NNReal.coe_le_coe]
  obtain ⟨M, hM⟩ := hcompact.exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨p, hp⟩ := hf 0 (fun i => by simp)
  have hline (x : Fin d → ℂ) (hx : x ∈ polydisc r) (w : ℂ) (hw : ‖w‖₊ ≤ ρ) :
      w • x ∈ polydisc R := by
    intro i
    change ‖w • x i‖₊ ≤ R i
    rw [nnnorm_smul]
    exact (mul_le_mul' hw (hx i)).trans (hρR i).le
  have hseries (x : Fin d → ℂ) (hx : x ∈ polydisc r) :
      HasSum (fun n => p n (fun _ => x)) (f x) ∧
      ∀ n, ‖p n (fun _ => x)‖ ≤ M * (ρ : ℝ)⁻¹ ^ n := by
    let l := ContinuousLinearMap.toSpanSingleton ℂ x
    let g : ℂ → ℂ := f ∘ l
    have hd : DifferentiableOn ℂ g (closedBall 0 (ρ : ℝ)) := by
      intro w hw
      have hw' : ‖w‖₊ ≤ ρ := by exact_mod_cast (mem_closedBall_zero_iff.mp hw)
      exact ((hf _ (hline x hx w hw')).differentiableAt.comp w l.differentiableAt).differentiableWithinAt
    have hp' : HasFPowerSeriesAt g (p.compContinuousLinearMap l) 0 :=
      HasFPowerSeriesAt.compContinuousLinearMap (u := l) (by simpa only [map_zero] using hp)
    have hq := hd.hasFPowerSeriesOnBall (zero_lt_one.trans hρ)
    have hcoeff (n : ℕ) :
        p n (fun _ => x) = cauchyPowerSeries g 0 ρ n (fun _ => 1) := by
      rw [← hp'.eq_formalMultilinearSeries hq.hasFPowerSeriesAt]
      change p n (fun _ => x) = (p.compContinuousLinearMap l) n (fun _ => 1)
      simp only [FormalMultilinearSeries.compContinuousLinearMap_apply, Function.comp_def,
        l, ContinuousLinearMap.toSpanSingleton_apply_one]
    refine ⟨?_, fun n => ?_⟩
    · have h1 : (1 : ℂ) ∈ eball (0 : ℂ) (ρ : ℝ≥0∞) := by
        simpa [mem_eball_zero_iff] using hρ
      simpa only [← hcoeff, zero_add, g, Function.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply_one, l] using hq.hasSum h1
    · rw [hcoeff, cauchyPowerSeries_apply]
      calc
        _ ≤ (ρ : ℝ) * ((ρ : ℝ)⁻¹ ^ n * ((ρ : ℝ)⁻¹ * M)) := by
          apply circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hρpos.le
          intro w hw
          have hw' : ‖w‖ = (ρ : ℝ) := mem_sphere_zero_iff_norm.mp hw
          simp only [sub_zero, norm_smul, norm_pow, norm_inv, one_div, hw']
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
          exact hM _ (hline x hx w (by exact_mod_cast hw'.le))
        _ = _ := by field_simp
  let P (n : ℕ) := ∑ k ∈ Finset.range n,
    Analytic.homogeneousPoly (Analytic.coeffOfFMS p) k
  have hsum : Summable (fun n : ℕ => M * (ρ : ℝ)⁻¹ ^ n) :=
    (summable_geometric_of_lt_one (inv_nonneg.mpr hρpos.le) (inv_lt_one_of_one_lt₀ hρreal)).mul_left M
  have hu := tendstoUniformlyOn_tsum_nat hsum (fun n x hx => (hseries x hx).2 n)
  refine ⟨P, (hu.congr_right (fun x hx => (hseries x hx).1.tsum_eq)).congr ?_⟩
  exact Eventually.of_forall fun n x _ => by
    simp only [P, map_sum, Analytic.eval_homogeneousPoly,
      ← Analytic.fms_apply_diag_eq_sum_coeff]

end Langlands.Analysis.SeveralComplex
