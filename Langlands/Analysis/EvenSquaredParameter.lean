import Mathlib.Analysis.Calculus.Deriv.Prod
import Langlands.Analysis.SmoothIntervalParameterIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Finite regularity in a squared variable -/

noncomputable section

open Filter Topology MeasureTheory Asymptotics
open scoped ContDiff

namespace Langlands.Analysis

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem contDiff_pow_sqrt_aux {F : Type (max u v)} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (n : ℕ) {g : E × ℝ → F} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ n (fun p : E × ℝ => p.2 ^ (n + 1) • g (p.1, Real.sqrt p.2)) := by
  induction n generalizing F with
  | zero =>
    simp only [Nat.cast_zero, contDiff_zero]
    exact (continuous_snd.pow _).smul (hg.continuous.comp
      (continuous_fst.prodMk continuous_snd.sqrt))
  | succ n ih =>
    let S := ContinuousLinearMap.snd ℝ E ℝ
    let L := (ContinuousLinearMap.fst ℝ E ℝ).prod (0 : E × ℝ →L[ℝ] ℝ)
    let R := (0 : E × ℝ →L[ℝ] E).prod S
    let D := fderiv ℝ g
    let q (p : E × ℝ) := (p.1, Real.sqrt p.2)
    let H (p : E × ℝ) := (p.2 / 2) • (D p).comp R +
      ((↑(n + 2 : ℕ) : ℝ) • S).smulRight (g p)
    have hD : ContDiff ℝ ∞ D := hg.fderiv_right (by simp)
    have hH : ContDiff ℝ ∞ H :=
      ((contDiff_snd.div_const _).smul (hD.clm_comp contDiff_const)).add
        (contDiff_const.smulRight hg)
    have hK := ih (hD.clm_comp (contDiff_const (c := L)))
    rw [Nat.cast_succ, contDiff_succ_iff_hasFDerivAt]
    refine ⟨fun p : E × ℝ => p.2 • (p.2 ^ (n+1) • (D (q p)).comp L) +
      p.2 ^ (n+1) • H (q p), (contDiff_snd.smul hK).add (ih hH), fun p => ?_⟩
    by_cases hp : p.2 = 0
    · rw [hasFDerivAt_iff_isLittleO, isLittleO_iff]
      intro c hc
      have ht : Continuous (fun x : E × ℝ => x.2 ^ (n+1) • g (q x)) :=
        (ih hg).continuous
      have he : ∀ᶠ x in 𝓝 p, ‖x.2 ^ (n+1) • g (q x)‖ < c :=
        ht.norm.continuousAt.eventually (gt_mem_nhds (by simpa [hp] using hc))
      filter_upwards [he] with x hx
      simp only [hp, zero_pow (Nat.succ_ne_zero _), zero_smul, add_zero,
        zero_apply, sub_zero]
      rw [pow_succ', mul_smul, norm_smul, mul_comm]
      exact mul_le_mul (le_of_lt hx) (by simpa [hp] using norm_snd_le (x - p))
        (norm_nonneg _) hc.le
    · have hq := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).prodMk
        (hasFDerivAt_snd.sqrt hp)
      have hd := ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).pow (n+2)).smul
        (((hg.differentiable (by simp)) (q p)).hasFDerivAt.comp p hq)
      have hs : p.2 * (1 / (2 * Real.sqrt p.2)) = Real.sqrt p.2 / 2 := by
        rcases lt_or_gt_of_ne hp with h|h
        · simp [Real.sqrt_eq_zero_of_nonpos h.le]
        · have hs' := Real.sqrt_pos.mpr h
          field_simp
          nlinarith [Real.sq_sqrt h.le]
      convert hd using 1
      · rfl
      apply ContinuousLinearMap.ext
      intro v
      simp [S, L, R, H, D, q, nsmul_eq_mul, -one_div, -mul_inv_rev]
      rw [show (v.1, 1 / (2 * √p.2) * v.2) = (v.1, (0 : ℝ)) +
        (1 / (2 * √p.2)) • ((0 : E), v.2) by ext <;> simp, map_add, map_smul]
      rw [pow_succ (n := n+1), smul_add, ← add_assoc]
      simp only [smul_smul]
      rw [mul_assoc (p.2 ^ (n+1)) p.2, hs]
      module

variable {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

private theorem smooth_factor {f : E × ℝ → F} (hf : ContDiff ℝ ∞ f) :
    ∃ g : E × ℝ → F, ContDiff ℝ ∞ g ∧ ∀ x r, f (x,r) = f (x,0) + r • g (x,r) := by
  let d (p : E × ℝ) := fderiv ℝ f p (0,1)
  have hd : ContDiff ℝ ∞ d := (hf.fderiv_right (by simp)).clm_apply contDiff_const
  let h (p : (E × ℝ) × ℝ) := d (p.1.1,p.2*p.1.2)
  have hh : ContDiff ℝ ∞ h := hd.comp (by fun_prop)
  refine ⟨_, contDiff_intervalIntegral_of_joint hh zero_le_one, fun x r => ?_⟩
  have hder (t : ℝ) : HasDerivAt (fun t => f (x,t*r)) (r • d (x,t*r)) t := by
    have hl := (hasDerivAt_const t x).prodMk ((hasDerivAt_id' t).mul_const r)
    have he := ((hf.differentiable (by simp)) (x,t*r)).hasFDerivAt.comp_hasDerivAt t hl
    rw [one_mul, show ((0 : E), r) = r • ((0 : E), (1 : ℝ)) by ext <;> simp, map_smul] at he
    exact he
  have hc : Continuous (fun t : ℝ => r • d (x,t*r)) := continuous_const.smul
    (hd.continuous.comp (by fun_prop))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t)
    (hc.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_smul, one_mul, zero_mul] at he
  exact (sub_eq_iff_eq_add'.mp he.symm)

private theorem smooth_even_factor {f : E × ℝ → F} (hf : ContDiff ℝ ∞ f)
    (he : ∀ x r, f (x,-r) = f (x,r)) :
    ∃ g : E × ℝ → F, ContDiff ℝ ∞ g ∧ (∀ x r, g (x,-r) = g (x,r)) ∧
      ∀ x r, f (x,r) = f (x,0) + r^2 • g (x,r) := by
  obtain ⟨g,hg,hfg⟩ := smooth_factor hf
  obtain ⟨h,hh,hgh⟩ := smooth_factor hg
  refine ⟨fun p => (2 : ℝ)⁻¹ • (h p + h (p.1,-p.2)),
    contDiff_const.smul (hh.add (hh.comp (contDiff_fst.prodMk contDiff_snd.neg))),
    fun x r => by simp [add_comm], fun x r => ?_⟩
  calc
    f (x,r) = (2 : ℝ)⁻¹ • (f (x,r) + f (x,-r)) := by rw [he]; module
    _ = _ := by
      rw [hfg x r, hfg x (-r), hgh x r, hgh x (-r)]
      module

private theorem smooth_even_expansion (n : ℕ) {f : E × ℝ → F} (hf : ContDiff ℝ ∞ f)
    (he : ∀ x r, f (x,-r) = f (x,r)) :
    ∃ P g : E × ℝ → F, ContDiff ℝ ∞ P ∧ ContDiff ℝ ∞ g ∧
      ∀ x r, f (x,r) = P (x,r^2) + (r^2)^n • g (x,r) := by
  induction n generalizing f with
  | zero => exact ⟨fun _ => 0, f, contDiff_const, hf, by simp⟩
  | succ n ih =>
    obtain ⟨g,hg,he',hfg⟩ := smooth_even_factor hf he
    obtain ⟨P,k,hP,hk,hgk⟩ := ih hg he'
    refine ⟨fun p => f (p.1,0) + p.2 • P p, k,
      (hf.comp (contDiff_fst.prodMk contDiff_const)).add (contDiff_snd.smul hP), hk, ?_⟩
    intro x r
    rw [hfg, hgk, smul_add, add_assoc, pow_succ' (r^2) n, mul_smul]

/-- A smooth family even in its last real argument has a jointly `Cⁿ` representative
in the squared argument, defined on the whole parameter space times the real line. -/
theorem exists_contDiff_of_even_sq (n : ℕ) {f : E × ℝ → F} (hf : ContDiff ℝ ∞ f)
    (he : ∀ x r, f (x,-r) = f (x,r)) :
    ∃ G : E × ℝ → F, ContDiff ℝ n G ∧ ∀ x s, 0 ≤ s → G (x,s) = f (x, Real.sqrt s) := by
  obtain ⟨P,g,hP,hg,heq⟩ := smooth_even_expansion (n+1) hf he
  let U : F ≃L[ℝ] ULift.{u} F := ContinuousLinearEquiv.ulift.symm
  have h := U.symm.contDiff.comp (contDiff_pow_sqrt_aux.{u,v} n (U.contDiff.comp hg))
  have hrem : ContDiff ℝ n (fun p : E × ℝ => p.2^(n+1) • g (p.1,Real.sqrt p.2)) := by
    simpa only [Function.comp_def, map_smul, ContinuousLinearEquiv.symm_apply_apply] using h
  refine ⟨_, (hP.of_le (by simp)).add hrem, fun x s hs => ?_⟩
  rw [heq, Real.sq_sqrt hs]

end Langlands.Analysis
