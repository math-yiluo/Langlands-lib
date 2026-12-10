import Langlands.Analysis.PolynomialExponentialLimitOneDim
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Leading terms of an exponential polynomial with continuous coefficients -/

noncomputable section

open Filter Set
open scoped Topology

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace Langlands.Analysis

/-- Real normalization for split exponent `α` and polynomial degree `k`. -/
def exponentialPolynomialScale (α : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  t ^ (-(k : ℝ)) * Real.exp (-α * t)

theorem tendsto_exponentialPolynomialScale {α : ℝ} (hα : 0 < α) (k : ℕ) :
    Tendsto (exponentialPolynomialScale α k) atTop (𝓝 0) :=
  tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (-(k : ℝ)) α hα

private def imaginaryPart (z : ℂ) : ℂ := z - (z.re : ℂ)

private theorem norm_exp_imaginaryPart (z : ℂ) (t : ℝ) :
    ‖Complex.exp (imaginaryPart z * (t : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  simp [imaginaryPart, Complex.mul_re]

private theorem scaledTerm (α : ℝ) (k d : ℕ) (z c : ℂ) {t : ℝ} (ht : 0 < t) (u : ℝ) :
    (exponentialPolynomialScale α k t : ℂ) *
        (c * ((t + u : ℝ) : ℂ) ^ d * Complex.exp (z * ((t + u : ℝ) : ℂ))) =
      (↑(t ^ ((d : ℝ) - (k : ℝ)) * Real.exp ((z.re - α) * t)) : ℂ) *
        (c * (↑((1 + u / t) ^ d) : ℂ) * Complex.exp (z * (u : ℂ))) *
        Complex.exp (imaginaryPart z * (t : ℂ)) := by
  have hu : t + u = t * (1 + u / t) := by
    field_simp [ht.ne']
  have hpow : (((t + u : ℝ) : ℂ) ^ d) =
      (↑(t ^ (d : ℝ)) : ℂ) * (↑((1 + u / t) ^ d) : ℂ) := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Real.rpow_natCast, hu, mul_pow]
  have he : z * ((t + u : ℝ) : ℂ) =
      imaginaryPart z * (t : ℂ) + (↑(z.re * t) : ℂ) + z * (u : ℂ) := by
    unfold imaginaryPart
    push_cast
    ring
  have hrt : t ^ ((d : ℝ) - (k : ℝ)) = t ^ (d : ℝ) * t ^ (-(k : ℝ)) := by
    rw [sub_eq_add_neg, Real.rpow_add ht]
  have hxt : Real.exp ((z.re - α) * t) = Real.exp (z.re * t) * Real.exp (-α * t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hpow, he, Complex.exp_add, Complex.exp_add, exponentialPolynomialScale, hrt, hxt]
  push_cast [Complex.ofReal_exp]
  ring

private theorem radialFactor_tendsto_zero {α : ℝ} {k d : ℕ} {z : ℂ}
    (h : z.re < α ∨ z.re = α ∧ d < k) :
    Tendsto (fun t : ℝ => t ^ ((d : ℝ) - (k : ℝ)) * Real.exp ((z.re - α) * t))
      atTop (𝓝 0) := by
  rcases h with h | ⟨h, hd⟩
  · have hb : 0 < α - z.re := sub_pos.mpr h
    simpa only [neg_sub] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((d : ℝ) - (k : ℝ)) (α - z.re) hb
  · have hk : 0 < (k : ℝ) - (d : ℝ) := sub_pos.mpr (by exact_mod_cast hd)
    simpa only [h, sub_self, zero_mul, Real.exp_zero, mul_one, neg_sub] using
      (tendsto_rpow_neg_atTop hk)

/-- If a positive exponent has a nonzero coefficient in an open phase domain,
some normalization has a nonzero limit along times tending to infinity. The
limit holds jointly for small changes in both the time and the phase. -/
def LeadingExponentialPolynomialStatement : Prop :=
  ∀ {V ι : Type*} [TopologicalSpace V] [Fintype ι] (U : Set V)
    (z : ι → ℂ) (d : ι → ℕ) (c : ι → V → ℂ),
    IsOpen U → Function.Injective (fun i => (z i, d i)) → (∀ i, Continuous (c i)) →
    (∃ i x, x ∈ U ∧ 0 < (z i).re ∧ c i x ≠ 0) →
    ∃ (α : ℝ) (k : ℕ) (x₀ : V) (T : ℕ → ℝ) (l : ℂ),
      0 < α ∧ x₀ ∈ U ∧ Tendsto T atTop atTop ∧ l ≠ 0 ∧
      Tendsto (fun p : ℕ × (ℝ × V) => (exponentialPolynomialScale α k (T p.1) : ℂ) *
        ∑ i, c i p.2.2 * (↑(T p.1 + p.2.1) : ℂ) ^ d i *
          Complex.exp (z i * (↑(T p.1 + p.2.1) : ℂ)))
        (atTop ×ˢ 𝓝 (0, x₀)) (𝓝 l)

theorem leadingExponentialPolynomial : LeadingExponentialPolynomialStatement := by
  classical
  intro V ι _ _ U z d c hU hzd hc hpos
  let A : Finset ι := Finset.univ.filter fun i => ∃ x ∈ U, c i x ≠ 0
  obtain ⟨i₀, x, hx, hp, hnz⟩ := hpos
  have hi₀ : i₀ ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx, hnz⟩
  obtain ⟨i₁, hi₁, hmax⟩ := A.exists_max_image (fun i => (z i).re) ⟨i₀, hi₀⟩
  let α := (z i₁).re
  have hα : 0 < α := hp.trans_le (hmax _ hi₀)
  let H := A.filter fun i => (z i).re = α
  have hi₁' : i₁ ∈ H := Finset.mem_filter.mpr ⟨hi₁, rfl⟩
  obtain ⟨i₂, hi₂, hdeg⟩ := H.exists_max_image d ⟨i₁, hi₁'⟩
  let k := d i₂
  let B := H.filter fun i => d i = k
  have hi₂' : i₂ ∈ B := Finset.mem_filter.mpr ⟨hi₂, rfl⟩
  obtain ⟨x₀, hx₀, hx₀'⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hi₂).1).2
  let phase (i : ι) (t : ℝ) := Complex.exp (imaginaryPart (z i) * (t : ℂ))
  have hs : IsCompact (Set.pi univ fun _ : ι => Metric.sphere (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_sphere _ _
  obtain ⟨w, hw, φ, hφ, hφw⟩ := hs.tendsto_subseq
    (x := fun j i => phase i (j : ℝ)) fun j i _ => by
      simpa only [Metric.mem_sphere, dist_zero_right] using norm_exp_imaginaryPart (z i) j
  have hw₁ (i : ι) : ‖w i‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using hw i (Set.mem_univ i)
  have hfreq : Set.InjOn (fun i => imaginaryPart (z i)) B := by
    intro i hi j hj hij
    have hzi := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
    have hzj := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
    have hdi := (Finset.mem_filter.mp hi).2
    have hdj := (Finset.mem_filter.mp hj).2
    apply hzd
    apply Prod.ext _ (hdi.trans hdj.symm)
    simpa only [imaginaryPart, hzi, hzj, sub_left_inj] using hij
  have hphase : ∃ q : ℝ, ∑ i ∈ B, (c i x₀ * w i) * phase i q ≠ 0 := by
    by_contra! h
    have hz := PolyExpLimit.ev_eq_zero_of_forall B (fun i => imaginaryPart (z i)) hfreq
      (fun i => Polynomial.C (c i x₀ * w i))
      (fun q => by simpa only [PolyExpLimit.ev, Polynomial.eval_C, phase] using h q) i₂ hi₂'
    have hw₂ : w i₂ ≠ 0 := fun h => by simpa [h] using hw₁ i₂
    apply mul_ne_zero hx₀' hw₂
    simpa using congrArg (Polynomial.eval 0) hz
  obtain ⟨q, hq⟩ := hphase
  let T (j : ℕ) : ℝ := (φ j : ℝ) + q
  have hT : Tendsto T atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
  let l := ∑ i ∈ B, (c i x₀ * w i) * phase i q
  refine ⟨α, k, x₀, T, l, hα, hx₀, hT, hq, ?_⟩
  let f : Filter (ℕ × (ℝ × V)) := atTop ×ˢ 𝓝 (0, x₀)
  have ht : Tendsto (fun p : ℕ × (ℝ × V) => T p.1) f atTop := hT.comp tendsto_fst
  have hu : Tendsto (fun p : ℕ × (ℝ × V) => p.2.1) f (𝓝 0) :=
    (continuous_fst.tendsto (0, x₀)).comp tendsto_snd
  have hx : Tendsto (fun p : ℕ × (ℝ × V) => p.2.2) f (𝓝 x₀) :=
    (continuous_snd.tendsto (0, x₀)).comp tendsto_snd
  have hphaseT (i : ι) :
      Tendsto (fun p : ℕ × (ℝ × V) => phase i (T p.1)) f (𝓝 (w i * phase i q)) := by
    have hp := ((continuous_apply i).tendsto w).comp hφw
    refine ((hp.comp tendsto_fst).mul_const (phase i q)).congr fun p => ?_
    simp only [Function.comp_apply, T, phase, Complex.ofReal_add, mul_add, Complex.exp_add]
  have hcoefficient (i : ι) : Tendsto (fun p : ℕ × (ℝ × V) =>
      c i p.2.2 * (↑((1 + p.2.1 / T p.1) ^ d i) : ℂ) *
        Complex.exp (z i * (p.2.1 : ℂ))) f (𝓝 (c i x₀)) := by
    have hr := (tendsto_const_nhds (x := (1 : ℝ))).add (hu.mul (tendsto_inv_atTop_zero.comp ht))
    have he := Complex.continuous_exp.continuousAt.tendsto.comp
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp hu).const_mul (z i))
    simpa only [Function.comp_apply, div_eq_mul_inv, zero_mul, mul_zero, add_zero, one_pow,
      Complex.ofReal_zero, Complex.ofReal_one, Complex.exp_zero, mul_one] using
        (((hc i).continuousAt.tendsto.comp hx).mul
          (Complex.continuous_ofReal.continuousAt.tendsto.comp (hr.pow (d i)))).mul he
  change Tendsto _ f (𝓝 (∑ i ∈ B, (c i x₀ * w i) * phase i q))
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_ite_mem_eq B (fun i => (c i x₀ * w i) * phase i q)]
  refine tendsto_finsetSum _ fun i _ => ?_
  by_cases hi : i ∈ A
  · by_cases hib : i ∈ B
    · have hzi := (Finset.mem_filter.mp (Finset.mem_filter.mp hib).1).2
      have hdi := (Finset.mem_filter.mp hib).2
      simp only [hib, ↓reduceIte, mul_assoc]
      refine ((hcoefficient i).mul (hphaseT i)).congr' ?_
      filter_upwards [ht.eventually_gt_atTop 0] with p hp
      simpa only [hzi, hdi, sub_self, Real.rpow_zero, zero_mul, Real.exp_zero, mul_one,
        Complex.ofReal_one, one_mul, phase, mul_assoc] using
        (scaledTerm α k (d i) (z i) (c i p.2.2) hp p.2.1).symm
    · have hlt : (z i).re < α ∨ (z i).re = α ∧ d i < k := by
        rcases lt_or_eq_of_le (hmax i hi) with h | h
        · exact Or.inl h
        · have hiH : i ∈ H := Finset.mem_filter.mpr ⟨hi, h⟩
          have hne : d i ≠ k := fun he => hib (Finset.mem_filter.mpr ⟨hiH, he⟩)
          exact Or.inr ⟨h, lt_of_le_of_ne (hdeg i hiH) hne⟩
      simp only [hib, ↓reduceIte]
      have hr := Complex.continuous_ofReal.continuousAt.tendsto.comp
        ((radialFactor_tendsto_zero hlt).comp ht)
      have hf := ((hr.mul (hcoefficient i)).mul (hphaseT i))
      simp only [Complex.ofReal_zero, zero_mul] at hf
      refine hf.congr' ?_
      filter_upwards [ht.eventually_gt_atTop 0] with p hp
      exact (scaledTerm α k (d i) (z i) (c i p.2.2) hp p.2.1).symm
  · have hib : i ∉ B := fun h => hi (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1
    simp only [hib, ↓reduceIte]
    have hU' := hx.eventually (hU.mem_nhds hx₀)
    refine (tendsto_const_nhds (x := (0 : ℂ))).congr' ?_
    filter_upwards [hU'] with p hp
    have hz : c i p.2.2 = 0 := by
      by_contra hz
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2.2, hp, hz⟩)
    simp [hz]

end Langlands.Analysis
