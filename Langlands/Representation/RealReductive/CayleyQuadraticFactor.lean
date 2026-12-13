import Langlands.LinearAlgebra.GMFamilySmoothDivision
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Recovering signed factors from one quadratic discriminant -/

set_option autoImplicit false

open Filter Set Topology
open scoped ContDiff

namespace Langlands.RealReductive



variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem divide_last_coordinate {W : E × ℝ → ℝ} (hW : ContDiff ℝ ∞ W)
    (hz : ∀ Y, W (Y, 0) = 0) :
    ∃ B : E × ℝ → ℝ, ContDiff ℝ ∞ B ∧ ∀ p : E × ℝ, W p = p.2 * B p := by
  let l := ContinuousLinearMap.snd ℝ E ℝ
  have hl : l ≠ 0 := fun h => one_ne_zero (show (1 : ℝ) = 0 from DFunLike.congr_fun h (0, 1))
  obtain ⟨u, hu, he⟩ := GMFamily.smooth_factor_hyperplanes ({()} : Finset Unit) (fun _ => l)
    (fun _ _ => hl) (by simp) (Complex.ofRealCLM.contDiff.comp hW) (fun _ _ => by
      rintro ⟨Y, t⟩ (ht : t = 0)
      simp [ht, hz])
  refine ⟨fun p => (Complex.I * u p).re, Complex.reCLM.contDiff.comp (contDiff_const.mul hu), fun p => ?_⟩
  have h : (W p : ℂ) = Complex.I * p.2 * u p := by
    simpa [GMFamily.imaginaryFactor, l] using he p
  rw [mul_comm Complex.I, mul_assoc] at h
  simpa [Complex.mul_re] using congrArg Complex.re h

private theorem compact_sqrt [FiniteDimensional ℝ E] {b : E → ℝ}
    (hb : ContDiff ℝ ∞ b) (h1 : b 0 = 1) :
    ∃ d : E → ℝ, ContDiff ℝ ∞ d ∧ HasCompactSupport d ∧ d 0 = 1 ∧
      ∀ᶠ p in 𝓝 0, d p ^ 2 = b p := by
  have hpos : {x | 0 < b x} ∈ 𝓝 0 := hb.continuous.continuousAt.eventually
    (lt_mem_nhds (by rw [h1]; norm_num))
  obtain ⟨φ, hs, hc, hφ, -, hφ1⟩ := exists_contDiff_tsupport_subset (n := ⊤) hpos
  let d x := Real.smoothTransition (2 * φ x) * Real.sqrt (b x)
  have he : ∀ᶠ p in 𝓝 0, d p = Real.sqrt (b p) := by
    filter_upwards [hφ.continuous.continuousAt.eventually
      (lt_mem_nhds (show 1/2 < φ 0 by rw [hφ1]; norm_num))] with x hx
    dsimp only [d]
    rw [Real.smoothTransition.one_of_one_le (by linarith), one_mul]
  have hzero (x) (hx : x ∉ tsupport φ) : d x = 0 := by
    simp [d, image_eq_zero_of_notMem_tsupport hx]
  refine ⟨d, ?_, HasCompactSupport.intro hc hzero, by rw [he.self_of_nhds, h1, Real.sqrt_one], ?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ tsupport φ
    · exact (Real.smoothTransition.contDiffAt.comp x (contDiffAt_const.mul hφ.contDiffAt)).mul
        (hb.contDiffAt.sqrt (ne_of_gt (hs hx)))
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (show d =ᶠ[𝓝 x] fun _ => 0 from ((isClosed_tsupport φ).isOpen_compl.eventually_mem hx).mono hzero)
  · filter_upwards [he, hpos] with x hx hp
    rw [hx, Real.sq_sqrt (le_of_lt hp)]

omit [NormedSpace ℝ E] in
private theorem recover_axis {B F : E × ℝ → ℂ} {a : ℂ} {q : ℝ → ℝ}
    (hB : Continuous B) (hF : Continuous F) (hq : Continuous q) (hq0 : q 0 = 0)
    (he : ∀ (p : E × ℝ), p.2 ≠ 0 → F p ^ 2 = a * B (p.1, q p.2)) :
    F 0 ^ 2 = a * B 0 := by
  have hl : Tendsto (fun t : ℝ => F (0, t) ^ 2) (𝓝[≠] 0) (𝓝 (F 0 ^ 2)) :=
    ((hF.comp (continuous_const.prodMk continuous_id)).pow 2).continuousAt.continuousWithinAt
  have hr : Tendsto (fun t : ℝ => a * B (0, q t)) (𝓝[≠] 0) (𝓝 (a * B (0, q 0))) :=
    (continuous_const.mul (hB.comp (continuous_const.prodMk hq))).continuousAt.continuousWithinAt
  rw [hq0] at hr
  have ht : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 := self_mem_nhdsWithin
  exact tendsto_nhds_unique (hl.congr' (ht.mono fun t ht => he (0,t) ht)) hr

omit [NormedSpace ℝ E] in
private theorem recover_sign {F D : E × ℝ → ℂ} {q : ℝ → ℝ}
    (hF : Continuous F) (hD : Continuous D) (hq : Continuous q) (hq0 : q 0 = 0)
    (h0 : F 0 = D 0) (hn : F 0 ≠ 0)
    (he : ∀ᶠ p : E × ℝ in 𝓝 0, p.2 ≠ 0 → F p ^ 2 = D (p.1, q p.2) ^ 2) :
    ∀ᶠ p : E × ℝ in 𝓝 0, p.2 ≠ 0 → F p ≠ 0 ∧ F p = D (p.1, q p.2) := by
  have hc : Continuous (fun p : E × ℝ => F p + D (p.1, q p.2)) :=
    hF.add (hD.comp (continuous_fst.prodMk (hq.comp continuous_snd)))
  have hn' : F 0 + D ((0 : E × ℝ).1, q (0 : E × ℝ).2) ≠ 0 := by
    change F 0 + D (0, q 0) ≠ 0
    rw [hq0, show ((0,0) : E × ℝ) = 0 from rfl, ← h0, ← two_mul]
    exact mul_ne_zero two_ne_zero hn
  filter_upwards [he, hF.continuousAt.eventually_ne hn, hc.continuousAt.eventually_ne hn'] with p hp hp' hp''
  intro ht
  exact ⟨hp', (sq_eq_sq_iff_eq_or_eq_neg.mp (hp ht)).resolve_right fun h => hp'' (by simp [h])⟩

omit [NormedSpace ℝ E] in
private theorem recover_normalized_axis {F : E × ℝ → ℂ} {B d : E × ℝ → ℝ}
    {a : ℂ} {q : ℝ → ℝ} (hB : Continuous B) (hd : Continuous d) (hd0 : d 0 = 1)
    (hd2 : ∀ᶠ p in 𝓝 0, d p ^ 2 = B p / B 0) (hnB : B 0 ≠ 0)
    (hF : Continuous F) (ha : a ≠ 0) (hq : Continuous q) (hq0 : q 0 = 0)
    (he : ∀ (p : E × ℝ), p.2 ≠ 0 → F p ^ 2 = a * (B (p.1, q p.2) : ℂ)) :
    F 0 ≠ 0 ∧ ∀ᶠ p : E × ℝ in 𝓝 0, p.2 ≠ 0 → F p ≠ 0 ∧ F p = F 0 * d (p.1, q p.2) := by
  have h0 := recover_axis (Complex.continuous_ofReal.comp hB) hF hq hq0 he
  change F 0 ^ 2 = a * (B 0 : ℂ) at h0
  have hn : F 0 ≠ 0 := by
    intro h
    exact mul_ne_zero ha (Complex.ofReal_ne_zero.mpr hnB) (by rw [← h0, h]; norm_num)
  refine ⟨hn, recover_sign (D := fun p => F 0 * d p) hF
    (continuous_const.mul (Complex.continuous_ofReal.comp hd)) hq hq0 (by simp [hd0]) hn ?_⟩
  have ht : Tendsto (fun p : E × ℝ => (p.1, q p.2)) (𝓝 0) (𝓝 0) := by
    simpa [hq0, show ((0,0) : E × ℝ) = 0 from rfl] using (continuous_fst.prodMk (hq.comp (continuous_snd (X := E)))).tendsto 0
  filter_upwards [ht.eventually hd2] with p hp
  intro h
  rw [he p h, mul_pow, h0, ← Complex.ofReal_pow, hp, Complex.ofReal_div, mul_assoc,
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hnB)]

/-- The nonzero leading term on one axis determines a common smooth factor.
The two continuous quotients have a constant relative normalization at the origin. -/
theorem exists_common_quadratic_factor [FiniteDimensional ℝ E] {W : E × ℝ → ℝ}
    (hW : ContDiff ℝ ∞ W) {F F' : E × ℝ → ℂ} (hF : Continuous F) (hF' : Continuous F')
    (hn : F 0 ≠ 0) {a a' : ℂ} (ha : a ≠ 0) (ha' : a' ≠ 0)
    (he : ∀ p : E × ℝ, ((p.2 : ℂ) * F p) ^ 2 = a * W (p.1, p.2 ^ 2))
    (he' : ∀ p : E × ℝ, ((|p.2| : ℝ) * F' p) ^ 2 = a' * W (p.1, -(p.2 ^ 2))) :
    ∃ (b : ℂ) (D : E × ℝ → ℂ), b ≠ 0 ∧ ContDiff ℝ ∞ D ∧ HasCompactSupport D ∧ D 0 ≠ 0 ∧
      ∀ᶠ p : E × ℝ in 𝓝 0, p.2 ≠ 0 → F p ≠ 0 ∧ F' p ≠ 0 ∧
        F p = D (p.1, p.2 ^ 2) ∧ F' p = b * D (p.1, -(p.2 ^ 2)) := by
  have hz (Y : E) : W (Y, 0) = 0 := by simpa [ha] using (he (Y, 0)).symm
  obtain ⟨B,hB,h⟩ := divide_last_coordinate hW hz
  have h₁ (p : E × ℝ) (ht : p.2 ≠ 0) : F p ^ 2 = a * (B (p.1, p.2 ^ 2) : ℂ) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr ht))
    rw [← mul_pow, he, h, Complex.ofReal_mul, Complex.ofReal_pow, mul_left_comm]
  have h₂ (p : E × ℝ) (ht : p.2 ≠ 0) : F' p ^ 2 = -a' * (B (p.1, -(p.2 ^ 2)) : ℂ) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr ht)))
    rw [← mul_pow, he', h, Complex.ofReal_mul, ← Complex.ofReal_pow, sq_abs]
    simp only [Complex.ofReal_neg]
    ring
  have hq : Continuous (fun t : ℝ => t ^ 2) := continuous_id.pow 2
  have hq0 : (0 : ℝ) ^ 2 = 0 := by norm_num
  have h0 := recover_axis (Complex.continuous_ofReal.comp hB.continuous) hF hq hq0 h₁
  have hnb : B 0 ≠ 0 := by
    intro h
    exact pow_ne_zero 2 hn (by simpa [h] using h0)
  obtain ⟨d,hd,hc,hd0,hd2⟩ := compact_sqrt (hB.div_const (B 0)) (div_self hnb)
  obtain ⟨-, hl⟩ := recover_normalized_axis hB.continuous hd.continuous hd0 hd2 hnb hF ha hq hq0 h₁
  obtain ⟨hn', hr⟩ := recover_normalized_axis hB.continuous hd.continuous hd0 hd2 hnb hF'
    (neg_ne_zero.mpr ha') hq.neg (by simp) h₂
  refine ⟨F' 0 / F 0, fun p => F 0 * d p, div_ne_zero hn' hn,
    contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hd),
    HasCompactSupport.intro hc (fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx]),
    by simp [hd0, hn], ?_⟩
  filter_upwards [hl, hr] with p hp hp'
  intro ht
  exact ⟨(hp ht).1, (hp' ht).1, (hp ht).2, by rw [(hp' ht).2, ← mul_assoc, div_mul_cancel₀ _ hn]; rfl⟩

end Langlands.RealReductive
