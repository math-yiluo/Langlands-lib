import Langlands.Stabilization.Ordinary.Spectral.LaplaceSelection
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-! # Real strips from exponential growth along Weyl orbits -/

noncomputable section
set_option autoImplicit false

open Filter
open scoped Classical Topology

namespace Langlands.Stabilization.Ordinary.Spectral.DiscretePowers

section PowerSums

variable {I : Type*} [Fintype I]

/-- Applying the difference of the shift and a scalar preserves convergence
to zero. The difference multiplies each geometric term by a linear factor. -/
private theorem tendsto_weighted (b : I → ℂ)
    (h : Tendsto (fun n : ℕ => ∑ i, b i ^ n) atTop (𝓝 0)) (s : Finset I) :
    Tendsto (fun n : ℕ => ∑ i, (∏ j ∈ s, (b i - b j)) * b i ^ n) atTop (𝓝 0) := by
  induction s using Finset.induction_on with
  | empty => simpa using h
  | @insert j s hj ih =>
    have hl := (ih.comp (tendsto_add_atTop_nat 1)).sub (ih.const_mul (b j))
    rw [mul_zero, sub_zero] at hl
    refine hl.congr' (Eventually.of_forall fun n => ?_)
    simp only [Function.comp_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.prod_insert hj, pow_succ]
    ring

private theorem no_one_of_tendsto_pow_sum (b : I → ℂ)
    (h : Tendsto (fun n : ℕ => ∑ i, b i ^ n) atTop (𝓝 0)) (i : I) : b i ≠ 1 := by
  intro hi
  let s := Finset.univ.filter fun j => b j ≠ 1
  let t := Finset.univ.filter fun j => b j = 1
  let c := ∏ j ∈ s, (1 - b j)
  have hc : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j hj =>
    sub_ne_zero.mpr (Ne.symm (Finset.mem_filter.mp hj).2)
  have ht : t.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  have he (n : ℕ) : (∑ k, (∏ j ∈ s, (b k - b j)) * b k ^ n) = (t.card : ℂ) * c := by
    rw [← Finset.sum_subset (Finset.subset_univ t) (fun k hk hn => by
      have hk' : k ∈ s := Finset.mem_filter.mpr ⟨hk, fun he =>
        hn (Finset.mem_filter.mpr ⟨hk, he⟩)⟩
      rw [Finset.prod_eq_zero hk' (sub_self _), zero_mul])]
    calc
      _ = ∑ _k ∈ t, c := Finset.sum_congr rfl fun k hk => by
        rw [(Finset.mem_filter.mp hk).2, one_pow, mul_one]
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hl : Tendsto (fun _ : ℕ => (t.card : ℂ) * c) atTop (𝓝 0) :=
    (tendsto_weighted b h s).congr' (Eventually.of_forall he)
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ht)) hc
    (tendsto_nhds_unique tendsto_const_nhds hl)

/-- Repetitions among the bases of the powers are allowed. -/
theorem norm_le_of_pow_sum (a : I → ℂ) {C R : ℝ} (hR : 0 < R)
    (h : ∀ n : ℕ, ‖∑ i, a i ^ n‖ ≤ C * R ^ n) (i : I) : ‖a i‖ ≤ R := by
  by_contra! hlt
  have hp := hR.trans hlt
  let b := fun j => a j / a i
  have hl : Tendsto (fun n : ℕ => ∑ j, b j ^ n) atTop (𝓝 0) := by
    have hz := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hR.le hp.le)
      ((div_lt_one hp).mpr hlt)).const_mul C
    rw [mul_zero] at hz
    apply squeeze_zero_norm _ hz
    intro n
    simp only [b, div_pow, ← Finset.sum_div, norm_div, norm_pow, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (h n) (by positivity)
  exact no_one_of_tendsto_pow_sum b hl i (div_self (norm_pos_iff.mp hp))

end PowerSums

namespace Representatives

variable {V W Ω : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Group W] [Fintype W] {ρ : W →* V ≃ₗᵢ[ℝ] V} (Z : Representatives ρ Ω)

/-- Laplace transform of a sum of point masses at the translates of `n v`. -/
def orbitSum (v : V) (n : ℕ) (ω : Ω) : ℂ :=
  ∑ w : W, Complex.exp (Z.z ω (ρ w v)) ^ n

/-- The exponential rate is independent of the label. The multiplicative
constant may depend on it. -/
def OrbitGrowth (S : Set Ω) : Prop :=
  ∀ v : V, ∃ R : ℝ, 0 < R ∧ ∀ ω ∈ S, ∃ C : ℝ, ∀ n : ℕ, ‖Z.orbitSum v n ω‖ ≤ C * R ^ n

variable {Z} {S : Set Ω}

theorem OrbitGrowth.pointwise (h : Z.OrbitGrowth S) (v : V) :
    ∃ B : ℝ, ∀ ω ∈ S, (Z.z ω v).re ≤ B := by
  obtain ⟨R, hr, hR⟩ := h v
  refine ⟨Real.log R, fun ω hω => ?_⟩
  obtain ⟨C, hc⟩ := hR ω hω
  have hn := norm_le_of_pow_sum (fun w : W => Complex.exp (Z.z ω (ρ w v))) hr hc 1
  rw [map_one, Complex.norm_exp] at hn
  exact (Real.le_log_iff_exp_le hr).mpr hn

theorem OrbitGrowth.strip [CompleteSpace V] (h : Z.OrbitGrowth S) :
    ∃ r : ℝ, ∀ ω ∈ S, ‖Complex.reCLM.comp (Z.z ω)‖ ≤ r := by
  suffices ∃ r : ℝ, ∀ ω : S, ‖Complex.reCLM.comp (Z.z ω.val)‖ ≤ r by
    obtain ⟨r, hr⟩ := this
    exact ⟨r, fun ω hω => hr ⟨ω, hω⟩⟩
  apply banach_steinhaus (g := fun ω : S => Complex.reCLM.comp (Z.z ω.val))
  intro v
  obtain ⟨b, hb⟩ := h.pointwise v
  obtain ⟨c, hc⟩ := h.pointwise (-v)
  refine ⟨max b c, fun ω => ?_⟩
  change ‖(Z.z ω.val v).re‖ ≤ _
  rw [Real.norm_eq_abs, abs_le]
  have hl := hc ω.val ω.property
  rw [map_neg, Complex.neg_re] at hl
  exact ⟨neg_le.mp (hl.trans (le_max_right b c)), (hb ω.val ω.property).trans (le_max_left b c)⟩

theorem orbitGrowth_iff [CompleteSpace V] :
    Z.OrbitGrowth S ↔ ∃ r : ℝ, ∀ ω ∈ S, ‖Complex.reCLM.comp (Z.z ω)‖ ≤ r := by
  refine ⟨OrbitGrowth.strip, ?_⟩
  rintro ⟨r, hr⟩ v
  refine ⟨Real.exp (r * ‖v‖), Real.exp_pos _, fun ω hω => ⟨Fintype.card W, fun n => ?_⟩⟩
  calc
    _ ≤ ∑ w : W, ‖Complex.exp (Z.z ω (ρ w v)) ^ n‖ := norm_sum_le _ _
    _ ≤ ∑ _w : W, Real.exp (r * ‖v‖) ^ n := by
      refine Finset.sum_le_sum fun w _ => ?_
      rw [norm_pow, Complex.norm_exp]
      apply pow_le_pow_left₀ (Real.exp_pos _).le _ n
      apply Real.exp_le_exp.mpr
      have hb := (Complex.reCLM.comp (Z.z ω)).le_of_opNorm_le (hr ω hω) (ρ w v)
      rw [LinearIsometryEquiv.norm_map] at hb
      exact (le_abs_self _).trans hb
    _ = _ := by simp

end Representatives

end Langlands.Stabilization.Ordinary.Spectral.DiscretePowers
