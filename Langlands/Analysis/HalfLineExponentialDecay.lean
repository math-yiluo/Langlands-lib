import Langlands.Analysis.HalfLineFiniteQuotient

/-! # Exponential decay for square-integrable half-line equations -/

noncomputable section

open Set MeasureTheory Filter
open scoped InnerProductSpace

set_option autoImplicit false

namespace Langlands.Analysis

local notation "ray" => volume.restrict (Ioi (1 : ℝ))

/-- Exponential decay on the ray starting at one. -/
def HasHalfLineExponentialDecay (f : ℝ → ℂ) : Prop :=
  ∃ ε > (0 : ℝ), ∃ M ≥ (0 : ℝ), ∀ t ≥ 1, ‖f t‖ ≤ M * Real.exp (-ε * t)

private theorem exists_small_of_memLp_two {w : ℝ → ℂ} (hw : MemLp w 2 ray)
    {T η : ℝ} (hT : 1 ≤ T) (hη : 0 < η) :
    ∃ s > T, ‖w s‖ < η := by
  by_contra! h
  let μ : Measure ℝ := volume.restrict (Ioi T)
  have hμ : μ ≤ ray := Measure.restrict_mono (fun _ hs => lt_of_le_of_lt hT hs) le_rfl
  have hc : MemLp (fun _ : ℝ => η) 2 μ := by
    refine (hw.mono_measure hμ).mono aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioi (a := T))]
      with s hs
    simpa only [Real.norm_eq_abs, abs_of_nonneg hη.le] using h s hs
  have hfinite := (memLp_const_iff (μ := μ) (p := 2) (c := η) (by norm_num) (by simp)).mp hc
  rcases hfinite with hzero | hfinite
  · exact hη.ne' hzero
  · simp [μ, Real.volume_Ioi] at hfinite

private theorem variation_of_constants_interval {w g : ℝ → ℂ} {lam : ℂ}
    (hg : Continuous g) (hd : ∀ t, HasDerivAt w (lam * w t + g t) t) (a b t : ℝ) :
    (∫ s in a..b, Complex.exp (lam * (↑(t - s) : ℂ)) * g s) =
      Complex.exp (lam * (↑(t - b) : ℂ)) * w b -
        Complex.exp (lam * (↑(t - a) : ℂ)) * w a := by
  let e (s : ℝ) := Complex.exp (lam * (↑(t - s) : ℂ))
  have he (s : ℝ) : HasDerivAt e (-lam * e s) s := by
    have hs : HasDerivAt (fun v : ℝ => (↑(t - v) : ℂ)) (-1) s := by
      simpa using ((hasDerivAt_const s t).sub (hasDerivAt_id s)).ofReal_comp
    convert (hs.const_mul lam).cexp using 1
    simp [e, mul_comm]
  have hE (s : ℝ) : HasDerivAt (fun q => e q * w q) (e s * g s) s := by
    convert (he s).mul (hd s) using 1
    ring
  have hcont : Continuous fun s : ℝ => e s * g s :=
    (continuous_iff_continuousAt.mpr fun s => (he s).continuousAt).mul hg
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hE s)
    (hcont.intervalIntegrable a b)

private theorem interval_integral_exp_neg_le {a b d : ℝ} (hd : 0 < d) :
    (∫ s in a..b, Real.exp (-d * s)) ≤ Real.exp (-d * a) / d := by
  have hD (s : ℝ) :
      HasDerivAt (fun x => -d⁻¹ * Real.exp (-d * x)) (Real.exp (-d * s)) s := by
    convert (((hasDerivAt_id s).const_mul (-d)).exp.const_mul (-d⁻¹)) using 1
    · rfl
    · simp only [id_eq, mul_one]
      field_simp [hd.ne']
  have hC : Continuous (fun s : ℝ => Real.exp (-d * s)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hD s) (hC.intervalIntegrable a b)]
  rw [div_eq_mul_inv, mul_comm (Real.exp (-d * a)), neg_mul]
  have h : 0 ≤ d⁻¹ * Real.exp (-d * b) := mul_nonneg (inv_nonneg.mpr hd.le) (Real.exp_nonneg _)
  linarith

/-- A square-integrable solution of a scalar, constant-coefficient first-order
equation decays exponentially if its continuous forcing decays exponentially. -/
theorem hasHalfLineExponentialDecay_of_hasDerivAt_mul_add {w g : ℝ → ℂ} {lam : ℂ}
    (hw : MemLp w 2 ray) (hg : Continuous g)
    (hd : ∀ t, HasDerivAt w (lam * w t + g t) t)
    (hdec : HasHalfLineExponentialDecay g) :
    HasHalfLineExponentialDecay w := by
  obtain ⟨d, hdpos, M, hM, hgdec⟩ := hdec
  by_cases hlam : lam.re < 0
  · let e := min d (-lam.re) / 2
    have he : 0 < e := half_pos (lt_min hdpos (neg_pos.mpr hlam))
    have hed : e < d := lt_of_lt_of_le (half_lt_self (lt_min hdpos (neg_pos.mpr hlam)))
      (min_le_left _ _)
    have hel : lam.re ≤ -e := by
      have h := min_le_right d (-lam.re)
      dsimp [e]
      linarith
    refine ⟨e, he, ‖w 1‖ * Real.exp e + M / (d - e),
      add_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))
        (div_nonneg hM (sub_nonneg.mpr hed.le)), ?_⟩
    intro t ht
    let F (s : ℝ) := Complex.exp (lam * (↑(t - s) : ℂ)) * g s
    have hF : Continuous F := by unfold F; fun_prop
    have hnorm (s) :
        ‖F s‖ = Real.exp (lam.re * (t - s)) * ‖g s‖ := by
      simp [F, Complex.norm_exp, Complex.mul_re]
    have hB (s : ℝ) (hs : s ∈ Icc 1 t) :
        ‖F s‖ ≤ (M * Real.exp (-e * t)) * Real.exp (-(d - e) * s) := by
      rw [hnorm]
      calc
        _ ≤ Real.exp (lam.re * (t - s)) * (M * Real.exp (-d * s)) :=
          mul_le_mul_of_nonneg_left (hgdec s hs.1) (Real.exp_nonneg _)
        _ ≤ Real.exp (-e * (t - s)) * (M * Real.exp (-d * s)) :=
          mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hel (sub_nonneg.mpr hs.2)))
            (mul_nonneg hM (Real.exp_nonneg _))
        _ = _ := by
          rw [mul_left_comm (Real.exp (-e * (t - s))) M, mul_assoc M (Real.exp (-e * t)),
            ← Real.exp_add, ← Real.exp_add]
          congr 2
          ring
    have hIt : ‖∫ s in (1 : ℝ)..t, F s‖ ≤ (M / (d - e)) * Real.exp (-e * t) := by
      have hC : Continuous (fun s : ℝ => (M * Real.exp (-e * t)) * Real.exp (-(d - e) * s)) := by
        fun_prop
      calc
        _ ≤ ∫ s in (1 : ℝ)..t, ‖F s‖ := intervalIntegral.norm_integral_le_integral_norm ht
        _ ≤ ∫ s in (1 : ℝ)..t, (M * Real.exp (-e * t)) * Real.exp (-(d - e) * s) :=
          intervalIntegral.integral_mono_on ht (hF.norm.intervalIntegrable _ _)
            (hC.intervalIntegrable _ _) hB
        _ = (M * Real.exp (-e * t)) * ∫ s in (1 : ℝ)..t, Real.exp (-(d - e) * s) :=
          intervalIntegral.integral_const_mul _ _
        _ ≤ (M * Real.exp (-e * t)) * (Real.exp (-(d - e) * 1) / (d - e)) :=
          mul_le_mul_of_nonneg_left (interval_integral_exp_neg_le (sub_pos.mpr hed))
            (mul_nonneg hM (Real.exp_nonneg _))
        _ ≤ _ := by
          rw [show (M / (d - e)) * Real.exp (-e * t) =
              (M * Real.exp (-e * t)) * (1 / (d - e)) by ring]
          gcongr
          exact Real.exp_le_one_iff.mpr (by linarith)
    have htEq : w t = Complex.exp (lam * (↑(t - 1) : ℂ)) * w 1 +
        ∫ s in (1 : ℝ)..t, F s := by
      have h := variation_of_constants_interval hg hd 1 t t
      change (∫ s in (1 : ℝ)..t, F s) = _ at h
      simp only [sub_self, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at h
      rw [h]
      abel
    rw [htEq]
    refine (norm_add_le _ _).trans ?_
    rw [add_mul]
    refine add_le_add ?_ hIt
    rw [norm_mul, Complex.norm_exp]
    have h : (lam * (↑(t - 1) : ℂ)).re = lam.re * (t - 1) := by simp [Complex.mul_re]
    rw [h]
    calc
      _ ≤ Real.exp (-e * (t - 1)) * ‖w 1‖ :=
        mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hel (sub_nonneg.mpr ht))) (norm_nonneg _)
      _ = _ := by
        rw [mul_comm (Real.exp (-e * (t - 1))) ‖w 1‖, mul_assoc, ← Real.exp_add]
        congr 2
        ring
  · refine ⟨d, hdpos, M / d, div_nonneg hM hdpos.le, fun t ht => ?_⟩
    apply le_of_forall_pos_lt_add
    intro η hη
    obtain ⟨T, hT, hsmall⟩ := exists_small_of_memLp_two hw ht hη
    let F (s : ℝ) := Complex.exp (lam * (↑(t - s) : ℂ)) * g s
    have hF : Continuous F := by unfold F; fun_prop
    have hExp (s : ℝ) (hs : t ≤ s) : ‖Complex.exp (lam * (↑(t - s) : ℂ))‖ ≤ 1 := by
      rw [Complex.norm_exp, Real.exp_le_one_iff]
      simpa [Complex.mul_re] using mul_nonpos_of_nonneg_of_nonpos (le_of_not_gt hlam)
        (sub_nonpos.mpr hs)
    have hB (s : ℝ) (hs : s ∈ Icc t T) : ‖F s‖ ≤ M * Real.exp (-d * s) := by
      rw [show F s = Complex.exp (lam * (↑(t - s) : ℂ)) * g s from rfl, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hExp s hs.1)).trans (hgdec s (ht.trans hs.1))
    have hIt : ‖∫ s in t..T, F s‖ ≤ (M / d) * Real.exp (-d * t) := by
      have hC : Continuous (fun s : ℝ => M * Real.exp (-d * s)) := by fun_prop
      calc
        _ ≤ ∫ s in t..T, ‖F s‖ := intervalIntegral.norm_integral_le_integral_norm hT.le
        _ ≤ ∫ s in t..T, M * Real.exp (-d * s) :=
          intervalIntegral.integral_mono_on hT.le (hF.norm.intervalIntegrable _ _)
            (hC.intervalIntegrable _ _) hB
        _ ≤ _ := by
          rw [intervalIntegral.integral_const_mul]
          calc
            _ ≤ M * (Real.exp (-d * t) / d) :=
              mul_le_mul_of_nonneg_left (interval_integral_exp_neg_le hdpos) hM
            _ = _ := by ring
    have htEq : w t = Complex.exp (lam * (↑(t - T) : ℂ)) * w T - ∫ s in t..T, F s := by
      have h := variation_of_constants_interval hg hd t T t
      change (∫ s in t..T, F s) = _ at h
      simp only [sub_self, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at h
      rw [h, sub_sub_cancel]
    rw [htEq]
    have hTterm : ‖Complex.exp (lam * (↑(t - T) : ℂ)) * w T‖ < η := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hExp T hT.le)).trans_lt hsmall
    calc
      _ ≤ ‖Complex.exp (lam * (↑(t - T) : ℂ)) * w T‖ + ‖∫ s in t..T, F s‖ := norm_sub_le _ _
      _ < _ := by linarith

/-- A differentiable function and its continuous derivative in `L²` on the ray
give a uniform bound for the function on that ray. -/
theorem exists_norm_le_of_memLp_two_of_hasDerivAt {w v : ℝ → ℂ}
    (hw : MemLp w 2 ray) (hv : MemLp v 2 ray) (hvc : Continuous v)
    (hd : ∀ t, HasDerivAt w (v t) t) : ∃ M ≥ (0 : ℝ), ∀ t ≥ 1, ‖w t‖ ≤ M := by
  have hwc : Continuous w := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  let F (t : ℝ) := 2 * ⟪w t, v t⟫_ℝ
  let G (t : ℝ) := ‖w t‖ ^ 2 + ‖v t‖ ^ 2
  have hFc : Continuous F := continuous_const.mul (hwc.inner hvc)
  have hGc : Continuous G := (hwc.norm.pow 2).add (hvc.norm.pow 2)
  have hGi : IntegrableOn G (Ioi (1 : ℝ)) :=
    ((memLp_two_iff_integrable_sq_norm hw.aestronglyMeasurable).mp hw).add
      ((memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv)
  have hGn : ∀ t, 0 ≤ G t := fun t => add_nonneg (sq_nonneg ‖w t‖) (sq_nonneg ‖v t‖)
  have hFG (s : ℝ) : F s ≤ G s := by
    have h := norm_inner_le_norm (𝕜 := ℝ) (w s) (v s)
    rw [Real.norm_eq_abs] at h
    have hi := (abs_le.mp h).2
    change 2 * ⟪w s, v s⟫_ℝ ≤ ‖w s‖ ^ 2 + ‖v s‖ ^ 2
    nlinarith only [hi, sq_nonneg (‖w s‖ - ‖v s‖)]
  let B := ‖w 1‖ ^ 2 + ∫ s in Ioi (1 : ℝ), G s
  refine ⟨Real.sqrt B, Real.sqrt_nonneg _, fun t ht => Real.le_sqrt_of_sq_le ?_⟩
  have hFTC : (∫ s in (1 : ℝ)..t, F s) = ‖w t‖ ^ 2 - ‖w 1‖ ^ 2 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => (hd s).norm_sq)
      (hFc.intervalIntegrable _ _)
  have hle : (∫ s in (1 : ℝ)..t, F s) ≤ ∫ s in (1 : ℝ)..t, G s :=
    intervalIntegral.integral_mono_on ht (hFc.intervalIntegrable _ _) (hGc.intervalIntegrable _ _)
      (fun s _ => hFG s)
  have htail : (∫ s in (1 : ℝ)..t, G s) ≤ ∫ s in Ioi (1 : ℝ), G s := by
    rw [intervalIntegral.integral_of_le ht]
    exact setIntegral_mono_set hGi (ae_of_all _ hGn)
      (Filter.Eventually.of_forall fun _ hs => hs.1)
  dsimp only [B]
  linarith only [hFTC, hle, htail]

/-- Functions whose norms decay exponentially on the positive ray form a
complex submodule of the space of functions. -/
def halfLineExponentialDecaySubmodule : Submodule ℂ (ℝ → ℂ) where
  carrier := {f | HasHalfLineExponentialDecay f}
  zero_mem' := ⟨1, by norm_num, 0, le_rfl, fun _ _ => by simp⟩
  add_mem' {f g} hf hg := by
    obtain ⟨ef, hef, Mf, hMf, hf⟩ := hf
    obtain ⟨eg, heg, Mg, hMg, hg⟩ := hg
    refine ⟨min ef eg, lt_min hef heg, Mf + Mg, add_nonneg hMf hMg, fun t ht => ?_⟩
    have htf : Real.exp (-ef * t) ≤ Real.exp (-(min ef eg) * t) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _))
        (by linarith))
    have htg : Real.exp (-eg * t) ≤ Real.exp (-(min ef eg) * t) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _))
        (by linarith))
    rw [add_mul]
    exact (norm_add_le (f t) (g t)).trans
      (add_le_add ((hf t ht).trans (mul_le_mul_of_nonneg_left htf hMf))
        ((hg t ht).trans (mul_le_mul_of_nonneg_left htg hMg)))
  smul_mem' c f hf := by
    obtain ⟨e, he, M, hM, hf⟩ := hf
    refine ⟨e, he, ‖c‖ * M, mul_nonneg (norm_nonneg _) hM, fun t ht => ?_⟩
    change ‖c • f t‖ ≤ _
    rw [norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hf t ht) (norm_nonneg _)

variable {V Q : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup Q] [Module ℂ Q]

/-- In a square-integrable linear family of differential equations, exponential
decay on the kernel of a finite-dimensional quotient implies decay on the whole
family. The equation descends to an endomorphism of the quotient. -/
theorem hasHalfLineExponentialDecay_of_finiteDimensional_quotient [FiniteDimensional ℂ Q]
    (w : V →ₗ[ℂ] ℝ → ℂ) (A : Module.End ℂ V) (q : V →ₗ[ℂ] Q) (T : Module.End ℂ Q)
    (hq : Function.Surjective q) (hAT : ∀ x, q (A x) = T (q x))
    (hw : ∀ x, MemLp (w x) 2 ray)
    (hker : ∀ x, q x = 0 → HasHalfLineExponentialDecay (w x))
    (hd : ∀ x t, HasDerivAt (w x) (w (A x) t) t) (x : V) :
    HasHalfLineExponentialDecay (w x) := by
  let S := halfLineExponentialDecaySubmodule.comap w
  have hgen (lam : ℂ) (n : ℕ) (u : V) (hu : ((T - lam • 1) ^ n) (q u) = 0) : u ∈ S := by
    induction n generalizing u with
    | zero =>
      apply hker u
      simpa only [pow_zero, Module.End.one_apply] using hu
    | succ n ih =>
      let v := (A - lam • 1) u
      have hqv : q v = (T - lam • 1) (q u) := by
        simp only [v, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
          map_sub, map_smul, hAT]
      have hv : v ∈ S := by
        apply ih
        rw [hqv, ← Module.End.mul_apply, ← pow_succ]
        exact hu
      have hcv : Continuous (w v) := continuous_iff_continuousAt.mpr fun t =>
        (hd v t).continuousAt
      have hD (t : ℝ) : HasDerivAt (w u) (lam * w u t + w v t) t := by
        convert hd u t using 1
        simp only [v, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
          map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      exact hasHalfLineExponentialDecay_of_hasDerivAt_mul_add (hw u) hcv hD hv
  have hle : (⨆ lam : ℂ, T.maxGenEigenspace lam) ≤ S.map q := by
    refine iSup_le fun lam y hy => ?_
    obtain ⟨u, rfl⟩ := hq y
    obtain ⟨n, hn⟩ := (Module.End.mem_maxGenEigenspace T lam (q u)).mp hy
    exact ⟨u, hgen lam n u hn, rfl⟩
  rw [Module.End.iSup_maxGenEigenspace_eq_top] at hle
  obtain ⟨u, hu, he⟩ := hle (Submodule.mem_top : q x ∈ (⊤ : Submodule ℂ Q))
  have hdiff : x - u ∈ S := hker (x - u) (by rw [map_sub, he, sub_self])
  have hx : x ∈ S := by simpa only [sub_add_cancel] using S.add_mem hdiff hu
  exact hx

end Langlands.Analysis
