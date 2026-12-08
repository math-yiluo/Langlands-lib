import Langlands.Analysis.HalfLineExponentialDecay
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-! # Exponential decay of square-integrable solutions on a half-line -/

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace Interval

set_option autoImplicit false

namespace Langlands.Analysis

local notation "ray" => volume.restrict (Ioi (1 : ℝ))

/-- A function is bounded by an exponential of rate `η` on `[1, ∞)`. -/
def HasHalfLineExponentialDecayAtRate (η : ℝ) (f : ℝ → ℂ) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, 1 ≤ t → ‖f t‖ ≤ M * Real.exp (-η * t)

private theorem exists_small_on_tail {f : ℝ → ℂ} (hf : MemLp f 2 ray)
    {ε T : ℝ} (hε : 0 < ε) (hT : 1 ≤ T) :
    ∃ t ≥ T, ‖f t‖ ≤ ε := by
  by_contra! h
  have hf₂ : IntegrableOn (fun t => ‖f t‖ ^ 2) (Ioi (1 : ℝ)) :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hc : IntegrableOn (fun _ : ℝ => ε ^ 2) (Ioi T) := by
    refine (hf₂.mono_set (Ioi_subset_Ioi hT)).mono' aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ hε.le (h t ht.le).le 2
  have hfinite := (integrable_const_iff_isFiniteMeasure (pow_ne_zero 2 hε.ne')).mp hc
  simp [isFiniteMeasure_iff, Real.volume_Ioi] at hfinite

private theorem integral_exp_kernel {β : ℝ} (hβ : β ≠ 0) (t a b : ℝ) :
    (∫ s in a..b, Real.exp (β * (t - s))) =
      (Real.exp (β * (t - a)) - Real.exp (β * (t - b))) / β := by
  have hD (s : ℝ) : HasDerivAt (fun x => -Real.exp (β * (t - x)) / β)
      (Real.exp (β * (t - s))) s := by
    have h := (((hasDerivAt_id s).const_sub t).const_mul β).exp.neg.div_const β
    convert h using 1
    · funext x
      rfl
    · simp only [id_eq, mul_neg, mul_one, neg_neg, mul_div_cancel_right₀ _ hβ]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hD s)
    (Continuous.intervalIntegrable (by fun_prop) a b)]
  ring

private theorem interval_difference_le {f g : ℝ → ℂ} {lam : ℂ} {η M : ℝ}
    (hg : Continuous g) (hd : ∀ s, HasDerivAt f (lam * f s + g s) s)
    (h : ∀ s : ℝ, 1 ≤ s → ‖g s‖ ≤ M * Real.exp (-η * s))
    (t : ℝ) {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ‖Complex.exp (lam * ((t - b : ℝ) : ℂ)) * f b -
      Complex.exp (lam * ((t - a : ℝ) : ℂ)) * f a‖ ≤
      (M * Real.exp (-η * t)) * ∫ s in a..b, Real.exp ((lam.re + η) * (t - s)) := by
  let E (s : ℝ) := Complex.exp (lam * ((t - s : ℝ) : ℂ))
  have hE : Continuous E := by unfold E; fun_prop
  have hD (s : ℝ) : HasDerivAt (fun x => E x * f x) (E s * g s) s := by
    have hreal : HasDerivAt (fun x : ℝ => ((t - x : ℝ) : ℂ)) (-1 : ℂ) s := by
      simpa [Function.comp_def] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_id s).const_sub t)
    have hexp : HasDerivAt E (E s * (lam * -1)) s := (hreal.const_mul lam).cexp
    convert hexp.mul (hd s) using 1
    ring
  change ‖E b * f b - E a * f a‖ ≤ _
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hD s)
      ((hE.mul hg).intervalIntegrable (μ := volume) a b),
    ← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.norm_integral_le_integral_norm hab).trans ?_
  apply intervalIntegral.integral_mono_on hab ((hE.mul hg).norm.intervalIntegrable a b)
    (Continuous.intervalIntegrable (by fun_prop) a b)
  intro s hs
  have hEnorm : ‖E s‖ = Real.exp (lam.re * (t - s)) := by
    simp [E, Complex.norm_exp, Complex.mul_re]
  change ‖E s * g s‖ ≤ _
  rw [norm_mul, hEnorm]
  calc
    _ ≤ Real.exp (lam.re * (t - s)) * (M * Real.exp (-η * s)) :=
      mul_le_mul_of_nonneg_left (h s (ha.trans hs.1)) (Real.exp_pos _).le
    _ = _ := by
      rw [mul_left_comm, ← Real.exp_add, mul_assoc, ← Real.exp_add]
      congr 2
      ring

private theorem hasHalfLineExponentialDecay_of_hasDerivAt {f g : ℝ → ℂ} {lam : ℂ} {η : ℝ}
    (hg : Continuous g) (hd : ∀ t, HasDerivAt f (lam * f t + g t) t) (hf : MemLp f 2 ray)
    (hη : 0 < η) (hlam : lam.re < -η ∨ 0 ≤ lam.re)
    (hforce : HasHalfLineExponentialDecayAtRate η g) : HasHalfLineExponentialDecayAtRate η f := by
  obtain ⟨M, hM, h⟩ := hforce
  let β := lam.re + η
  rcases hlam with hn | hp
  · have hβ : β < 0 := by dsimp [β]; linarith
    have hβ' := neg_pos.mpr hβ
    refine ⟨M / (-β) + Real.exp η * ‖f 1‖, by positivity, fun t ht => ?_⟩
    have hkernel : (∫ s in (1 : ℝ)..t, Real.exp (β * (t - s))) ≤ 1 / (-β) := by
      have heq : (Real.exp (β * (t - 1)) - 1) / β =
          (1 - Real.exp (β * (t - 1))) / (-β) := by
        rw [div_neg_eq_neg_div, ← neg_div, neg_sub]
      rw [integral_exp_kernel hβ.ne, sub_self, mul_zero, Real.exp_zero, heq]
      exact div_le_div_of_nonneg_right (sub_le_self _ (Real.exp_pos _).le) (neg_pos.mpr hβ).le
    let c := Complex.exp (lam * ((t - 1 : ℝ) : ℂ)) * f 1
    have hdiff := (interval_difference_le hg hd h t le_rfl ht).trans
      (mul_le_mul_of_nonneg_left hkernel (mul_nonneg hM (Real.exp_pos _).le))
    have hdiff' : ‖f t - c‖ ≤ M / (-β) * Real.exp (-η * t) := by
      convert hdiff using 1
      · simp [c]
      · ring
    have hc : ‖c‖ ≤ (Real.exp η * ‖f 1‖) * Real.exp (-η * t) := by
      have hle : lam.re * (t - 1) ≤ η + -η * t := by
        have := mul_nonpos_of_nonpos_of_nonneg hβ.le (sub_nonneg.mpr ht)
        dsimp [β] at this
        linarith
      simp only [c, norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero]
      rw [mul_right_comm, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hle) (norm_nonneg _)
    calc
      ‖f t‖ = ‖f t - c + c‖ := by rw [sub_add_cancel]
      _ ≤ ‖f t - c‖ + ‖c‖ := norm_add_le _ _
      _ ≤ _ := by rw [add_mul]; exact add_le_add hdiff' hc
  · have hβ : 0 < β := add_pos_of_nonneg_of_pos hp hη
    refine ⟨M / β + 1, by positivity, fun t ht => ?_⟩
    obtain ⟨B, htB, hB⟩ := exists_small_on_tail hf (Real.exp_pos (-η * t)) ht
    have hkernel : (∫ s in t..B, Real.exp (β * (t - s))) ≤ 1 / β := by
      rw [integral_exp_kernel hβ.ne', sub_self, mul_zero, Real.exp_zero]
      exact div_le_div_of_nonneg_right (sub_le_self _ (Real.exp_pos _).le) hβ.le
    let c := Complex.exp (lam * ((t - B : ℝ) : ℂ)) * f B
    have hdiff := (interval_difference_le hg hd h t ht htB).trans
      (mul_le_mul_of_nonneg_left hkernel (mul_nonneg hM (Real.exp_pos _).le))
    have hdiff' : ‖c - f t‖ ≤ M / β * Real.exp (-η * t) := by
      convert hdiff using 1
      · simp [c]
      · ring
    have hc : ‖c‖ ≤ Real.exp (-η * t) := by
      have he : Real.exp (lam.re * (t - B)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hp (sub_nonpos.mpr htB))
      simp only [c, norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero]
      exact (mul_le_mul_of_nonneg_right he (norm_nonneg _)).trans (by simpa using hB)
    calc
      ‖f t‖ = ‖c - (c - f t)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖c‖ + ‖c - f t‖ := norm_sub_le _ _
      _ ≤ Real.exp (-η * t) + M / β * Real.exp (-η * t) := add_le_add hc hdiff'
      _ = _ := by ring

private def halfLineExponentialDecayRateSubmodule (η : ℝ) : Submodule ℂ (ℝ → ℂ) where
  carrier := {f | HasHalfLineExponentialDecayAtRate η f}
  zero_mem' := ⟨0, le_rfl, by simp⟩
  add_mem' := by
    rintro f g ⟨M, hM, hf⟩ ⟨N, hN, hg⟩
    refine ⟨M + N, add_nonneg hM hN, fun t ht => ?_⟩
    change ‖f t + g t‖ ≤ _
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hf t ht) (hg t ht))
  smul_mem' := by
    rintro c f ⟨M, hM, hf⟩
    refine ⟨‖c‖ * M, mul_nonneg (norm_nonneg _) hM, fun t ht => ?_⟩
    change ‖c • f t‖ ≤ _
    rw [norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hf t ht) (norm_nonneg _)

universe u v

private theorem exists_decay_rate_of_finite_spectrum {Q : Type v} [AddCommGroup Q] [Module ℂ Q]
    [FiniteDimensional ℂ Q] (T : Module.End ℂ Q) (a η₀ : ℝ) (hη₀ : 0 < η₀) :
    ∃ η : ℝ, 0 < η ∧ η ≤ η₀ ∧
      ∀ lam, T.HasEigenvalue lam → a - lam.re < -η ∨ 0 ≤ a - lam.re := by
  classical
  let roots := T.charpoly.roots.toFinset
  let gaps := (roots.filter fun lam => a < lam.re).image fun lam => lam.re - a
  let s := insert η₀ gaps
  have hs : s.Nonempty := ⟨η₀, Finset.mem_insert_self _ _⟩
  let e := s.min' hs
  have he : 0 < e := by
    have hm := Finset.min'_mem s hs
    change e ∈ insert η₀ gaps at hm
    rcases Finset.mem_insert.mp hm with heq | hm
    · exact heq.symm ▸ hη₀
    · obtain ⟨lam, hlam, heq⟩ := Finset.mem_image.mp (show e ∈ gaps from hm)
      rw [← heq]
      exact sub_pos.mpr (Finset.mem_filter.mp hlam).2
  have heη := Finset.min'_le s η₀ (Finset.mem_insert_self _ _)
  refine ⟨e / 2, by positivity, (half_le_self he.le).trans heη, fun lam hlam => ?_⟩
  by_cases h : a < lam.re
  · have hroot : lam ∈ roots := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots (LinearMap.charpoly_monic T).ne_zero]
      exact (Module.End.hasEigenvalue_iff_isRoot_charpoly T lam).mp hlam
    have hgap : lam.re - a ∈ s :=
      Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨lam, Finset.mem_filter.mpr ⟨hroot, h⟩, rfl⟩)
    have hle : e ≤ lam.re - a := Finset.min'_le s _ hgap
    left
    linarith
  · exact Or.inr (sub_nonneg.mpr (le_of_not_gt h))

/-- In a square-integrable linear family satisfying a first-order equation, a finite
endomorphism-compatible quotient allows exponential decay to propagate from its kernel
to the entire family. The rate depends only on the quotient spectrum, the scalar in
the equation, and the prescribed kernel rate. -/
def HalfLineFiniteQuotientExponentialDecayStatement : Prop :=
  ∀ {V : Type u} {Q : Type v} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup Q] [Module ℂ Q] [FiniteDimensional ℂ Q],
    ∀ (A : Module.End ℂ V) (q : V →ₗ[ℂ] Q) (T : Module.End ℂ Q) (a η₀ : ℝ),
      0 < η₀ → Function.Surjective q → (∀ x, q (A x) = T (q x)) →
      ∃ η : ℝ, 0 < η ∧ η ≤ η₀ ∧ ∀ w : V →ₗ[ℂ] ℝ → ℂ,
        (∀ x, MemLp (w x) 2 ray) →
        (∀ x, q x = 0 → HasHalfLineExponentialDecayAtRate η₀ (w x)) →
        (∀ x t, HasDerivAt (w x) ((a : ℂ) * w x t - w (A x) t) t) →
        ∀ x, HasHalfLineExponentialDecayAtRate η (w x)

theorem halfLineFiniteQuotientExponentialDecay : HalfLineFiniteQuotientExponentialDecayStatement.{u, v} := by
  intro V Q _ _ _ _ _ A q T a η₀ hη₀ hq hAT
  obtain ⟨η, hη, hηle, hgap⟩ := exists_decay_rate_of_finite_spectrum T a η₀ hη₀
  refine ⟨η, hη, hηle, fun w hL2 hker hd x => ?_⟩
  let S := (halfLineExponentialDecayRateSubmodule η).comap w
  have hker' (x : V) (hx : q x = 0) : x ∈ S := by
    obtain ⟨M, hM, hbound⟩ := hker x hx
    refine ⟨M, hM, fun t ht => (hbound t ht).trans ?_⟩
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hηle) (by linarith))) hM
  have hgen (lam : ℂ) (k : ℕ) (x : V) (hx : ((T - lam • 1) ^ k) (q x) = 0) :
      x ∈ S := by
    induction k generalizing x with
    | zero =>
      apply hker' x
      simpa only [pow_zero, Module.End.one_apply] using hx
    | succ k ih =>
      by_cases hx₀ : q x = 0
      · exact hker' x hx₀
      have hvec : T.HasGenEigenvector lam (k + 1) (q x) :=
        ⟨Module.End.mem_genEigenspace_nat.mpr hx, hx₀⟩
      have hlam := Module.End.hasEigenvalue_of_hasGenEigenvalue hvec.hasUnifEigenvalue
      let y := (A - lam • 1) x
      have hqy : q y = (T - lam • 1) (q x) := by
        simp only [y, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
          map_sub, map_smul, hAT]
      have hy : y ∈ S := by
        apply ih
        rw [hqy, ← Module.End.mul_apply, ← pow_succ]
        exact hx
      have hcy : Continuous (w y) := continuous_iff_continuousAt.mpr fun t =>
        (hd y t).continuousAt
      have hD (t : ℝ) : HasDerivAt (w x)
          (((a : ℂ) - lam) * w x t + (-w y) t) t := by
        convert hd x t using 1
        simp only [y, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
          map_sub, map_smul, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have hforce : HasHalfLineExponentialDecayAtRate η (w (-y)) := S.neg_mem hy
      rw [map_neg] at hforce
      exact hasHalfLineExponentialDecay_of_hasDerivAt hcy.neg hD (hL2 x) hη
        (by simpa only [Complex.sub_re, Complex.ofReal_re] using hgap lam hlam) hforce
  have hle : (⨆ lam : ℂ, T.maxGenEigenspace lam) ≤ S.map q := by
    refine iSup_le fun lam y hy => ?_
    obtain ⟨x, rfl⟩ := hq y
    obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace T lam (q x)).mp hy
    exact ⟨x, hgen lam k x hk, rfl⟩
  rw [Module.End.iSup_maxGenEigenspace_eq_top] at hle
  obtain ⟨y, hy, heq⟩ := hle (Submodule.mem_top : q x ∈ (⊤ : Submodule ℂ Q))
  have hx : x - y ∈ S := hker' (x - y) (by rw [map_sub, heq, sub_self])
  show x ∈ S
  simpa only [sub_add_cancel] using S.add_mem hx hy

end Langlands.Analysis
