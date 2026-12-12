import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Multilinear.Basic

/-! # Holomorphic extension of a real analytic germ in finite coordinates -/

noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal

set_option autoImplicit false

namespace Langlands.Analysis

variable {I : Type*} [Fintype I] {n : ℕ}

/-- Extend a real multilinear Taylor coefficient to complex coordinates by
expanding in the standard coordinate basis. -/
def extendRealMultilinearCoordinates
    (p : ContinuousMultilinearMap ℝ (fun _ : Fin n => I → ℝ) ℂ) :
    ContinuousMultilinearMap ℂ (fun _ : Fin n => I → ℂ) ℂ := by
  classical
  exact ∑ a : Fin n → I, p (fun j => Pi.single (a j) 1) •
    (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).compContinuousLinearMap
      (fun j => ContinuousLinearMap.proj (a j))

theorem extendRealMultilinearCoordinates_apply_ofReal
    (p : ContinuousMultilinearMap ℝ (fun _ : Fin n => I → ℝ) ℂ) (x : Fin n → I → ℝ) :
    extendRealMultilinearCoordinates p (fun j i => (x j i : ℂ)) = p x := by
  classical
  have hx : (fun j => ∑ i : I, x j i • (Pi.single i (1 : ℝ))) = x := by
    funext j i
    simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, mul_ite]
  conv_rhs => rw [← hx]
  rw [p.map_sum]
  simp only [extendRealMultilinearCoordinates, sum_apply, smul_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply, ContinuousLinearMap.proj_apply,
    p.map_smul_univ, Complex.real_smul, Complex.ofReal_prod, smul_eq_mul, mul_comm]

private theorem norm_extendRealMultilinearCoordinates_le
    (p : ContinuousMultilinearMap ℝ (fun _ : Fin n => I → ℝ) ℂ) :
    ‖extendRealMultilinearCoordinates p‖ ≤ (Fintype.card I : ℝ) ^ n * ‖p‖ := by
  classical
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun z => ?_
  simp only [extendRealMultilinearCoordinates, sum_apply, smul_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply, ContinuousLinearMap.proj_apply]
  have hb (i : I) : ‖(Pi.single i (1 : ℝ) : I → ℝ)‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_
    by_cases h : j = i <;> simp [h]
  calc
    _ ≤ ∑ a : Fin n → I,
        ‖p (fun j => Pi.single (a j) 1) • ∏ j, z j (a j)‖ := norm_sum_le _ _
    _ ≤ ∑ _a : Fin n → I, ‖p‖ * ∏ j, ‖z j‖ := by
      refine Finset.sum_le_sum fun a _ => ?_
      rw [norm_smul, norm_prod]
      apply mul_le_mul
      · exact p.unit_le_opNorm ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => hb (a j))
      · exact Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ =>
          norm_le_pi_norm (z j) (a j)
      · positivity
      · positivity
    _ = _ := by
      simp [nsmul_eq_mul, mul_assoc]

/-- A real analytic function of finitely many real coordinates has a
holomorphic germ agreeing with it on a neighborhood in the real slice. -/
theorem exists_holomorphic_germ_of_analyticAt_real {f : (I → ℝ) → ℂ} {x : I → ℝ}
    (hf : AnalyticAt ℝ f x) :
    ∃ F : (I → ℂ) → ℂ, AnalyticAt ℂ F (fun i => (x i : ℂ)) ∧
      (fun y : I → ℝ => F (fun i => (y i : ℂ))) =ᶠ[𝓝 x] f := by
  obtain ⟨p, R, hp⟩ := hf
  obtain ⟨r, hr₀, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  let q : FormalMultilinearSeries ℂ (I → ℂ) ℂ := fun n =>
    extendRealMultilinearCoordinates (p n)
  let d : ℝ≥0 := (Fintype.card I + 1 : ℕ)
  have hd : 0 < d := by dsimp [d]; positivity
  let s := r / d
  have hs : 0 < s := div_pos (by exact_mod_cast hr₀) hd
  have hds : (d : ℝ) * (s : ℝ) = r := by
    rw [show (s : ℝ) = (r : ℝ) / d by rfl]
    have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    field_simp
  obtain ⟨C, -, hC⟩ := p.norm_mul_pow_le_of_lt_radius (hr.trans_le hp.r_le)
  have hrate : (s : ℝ≥0∞) ≤ q.radius := by
    refine q.le_radius_of_bound C fun n => ?_
    calc
      ‖q n‖ * (s : ℝ) ^ n ≤ ((d : ℝ) ^ n * ‖p n‖) * (s : ℝ) ^ n := by
        refine mul_le_mul_of_nonneg_right ((norm_extendRealMultilinearCoordinates_le _).trans ?_)
          (by positivity)
        dsimp [d]
        push_cast
        gcongr
        linarith
      _ = ‖p n‖ * (r : ℝ) ^ n := by rw [← hds, mul_pow]; ring
      _ ≤ C := hC n
  have hq : 0 < q.radius := (by exact_mod_cast hs : (0 : ℝ≥0∞) < s).trans_le hrate
  refine ⟨fun z => q.sum (z - fun i => (x i : ℂ)), ?_, ?_⟩
  · exact (q.hasFPowerSeriesOnBall hq).analyticAt.comp_of_eq
      (analyticAt_id.sub analyticAt_const) (sub_self _)
  · filter_upwards [Metric.eball_mem_nhds x hp.r_pos] with y hy
    have hsub : y - x ∈ Metric.eball (0 : I → ℝ) R := by
      simpa only [Metric.mem_eball, edist_eq_enorm_sub, sub_zero] using hy
    have h := hp.sum hsub
    rw [show x + (y - x) = y by abel] at h
    change q.sum ((fun i => (y i : ℂ)) - fun i => (x i : ℂ)) = f y
    rw [show (fun i => (y i : ℂ)) - (fun i => (x i : ℂ)) =
      (fun i => ((y - x) i : ℂ)) by ext i; simp, h]
    exact tsum_congr fun n => extendRealMultilinearCoordinates_apply_ofReal (p n) _

/-- The extension is simultaneous for a finite set of output coordinates. -/
theorem exists_holomorphic_germ_of_analyticAt_real_pi {J : Type*} [Fintype J]
    {f : (I → ℝ) → J → ℂ} {x : I → ℝ} (hf : AnalyticAt ℝ f x) :
    ∃ F : (I → ℂ) → J → ℂ, AnalyticAt ℂ F (fun i => (x i : ℂ)) ∧
      (fun y : I → ℝ => F (fun i => (y i : ℂ))) =ᶠ[𝓝 x] f := by
  choose F ha he using fun j : J =>
    exists_holomorphic_germ_of_analyticAt_real ((analyticAt_pi_iff.mp hf) j)
  refine ⟨fun z j => F j z, analyticAt_pi_iff.mpr ha, ?_⟩
  filter_upwards [Filter.eventually_all.mpr he] with y hy
  exact funext hy

end Langlands.Analysis
