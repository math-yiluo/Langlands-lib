import Langlands.Stabilization.Ordinary.Spectral.FiniteExpansion
import Langlands.Stabilization.Ordinary.Spectral.TailEstimate
import Langlands.Stabilization.Ordinary.Spectral.OrbitShifts

/-! # Uniform real strips from estimates of individual discrete evaluations -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

open scoped Classical

namespace Langlands.Stabilization.Ordinary.Spectral.Multiplier

open DiscretePowers

variable {V W Ω : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Group W]
  {ρ : W →* V ≃ₗᵢ[ℝ] V} [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {r k t : ℝ} {B : ℝ → (V → ℂ) → ℂ}

/-- A bound at each positive radius. Only the strip and the exponential rate
are uniform in the radius. The bound uses the whole strip. -/
structure PointwiseEstimate (ρ : W →* V ≃ₗᵢ[ℝ] V) (B : ℝ → (V → ℂ) → ℂ) (k r : ℝ) : Prop where
  growth : 0 ≤ k
  width : 0 ≤ r
  bound : ∀ t : ℝ, 0 < t → ∃ C : ℝ, ∀ N : ℝ, 0 < N → ∀ g, BoundedTest ρ N g →
    ∀ U : ℝ, 0 < U → (∀ y : HermitianStrip ρ r, ‖laplace g y.z‖ ≤ U) →
      ‖B t g‖ ≤ C * Real.exp (k * N) * U

theorem Estimate.pointwise (h : Estimate ρ B) : ∃ k r, PointwiseEstimate ρ B k r := by
  obtain ⟨C, k, r, h⟩ := h
  refine ⟨k, r, h.growth.le, h.width, ?_⟩
  intro t ht
  refine ⟨C, ?_⟩
  intro N hN g hg U hU hu
  simpa only [Finset.sum_singleton] using h.tail (t / 2) (half_pos ht) N hN g hg U hU
    (fun y _ => hu y) {t} (by simpa using half_lt_self ht)

variable [Fintype W] {Z : Representatives ρ Ω} {d : ℝ → Ω → ℂ}

/-- The support cost of a translate contributes `k` to the growth exponent,
and the bound on the initial strip contributes `r`. -/
theorem PointwiseEstimate.orbitShift (h : PointwiseEstimate ρ B k r) (ht : 0 < t)
    {N : ℝ} (hN : 0 < N) {g : V → ℂ} (hg : BoundedTest ρ N g) :
    ∃ K : ℝ, ∀ v : V, ∀ n : ℕ, ‖B t (Multiplier.orbitShift ρ g v n)‖ ≤
      K * Real.exp ((k + r) * ‖v‖) ^ n := by
  obtain ⟨C, hC⟩ := h.bound t ht
  obtain ⟨b, hb⟩ := transforms_bounded (ℓ := fun y : HermitianStrip ρ r => y.z)
    (r := r) (a := fun y => laplace g y.z) (fun y => y.bound)
    ⟨g, hg.smooth, hg.compact, fun _ => rfl⟩
  let T := max b 1
  have hT : 0 < T := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨C * Real.exp (k * N) * (T * Fintype.card W), fun v n => ?_⟩
  let U := T * ((Fintype.card W : ℝ) * Real.exp (r * ‖v‖) ^ n)
  have hU : 0 < U := by unfold U; positivity
  refine (hC _ (add_pos_of_pos_of_nonneg hN (by positivity)) _ (hg.orbitShift v n)
    U hU ?_).trans_eq ?_
  · intro y
    rw [hg.laplace_orbitShift, norm_mul]
    refine mul_le_mul ((hb y).trans (le_max_left _ _)) ?_ (norm_nonneg _) hT.le
    calc
      _ ≤ ∑ w : W, ‖Complex.exp (y.z (ρ w v)) ^ n‖ := norm_sum_le _ _
      _ ≤ ∑ _w : W, Real.exp (r * ‖v‖) ^ n := by
        refine Finset.sum_le_sum fun w _ => ?_
        rw [norm_pow, Complex.norm_exp]
        exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr
          (by simpa using y.bound (ρ w v))) n
      _ = _ := by simp
  · unfold U
    rw [show k * (N + n * ‖v‖) = k * N + n * (k * ‖v‖) by ring,
      Real.exp_add, Real.exp_nat_mul, add_mul, Real.exp_add, mul_pow]
    ring

/-- A nonzero coefficient at positive radius has real part of operator
norm at most `k + r`, independently of the cost at that radius. -/
theorem FiniteExpansion.bound (hd : FiniteExpansion Z B d) (h : PointwiseEstimate ρ B k r)
    (ht : 0 < t) (ω : Ω) (hω : d t ω ≠ 0) : ‖Complex.reCLM.comp (Z.z ω)‖ ≤ k + r := by
  obtain ⟨N, hN, g, hg, hne, hz⟩ := Z.finite_filter ω (hd t ht.le).1.toFinset
  obtain ⟨K, hK⟩ := h.orbitShift ht hN hg
  let b := laplace g (Z.z ω) * d t ω
  have hb : 0 < ‖b‖ := norm_pos_iff.mpr (mul_ne_zero hne hω)
  have hv (v : V) : (Z.z ω v).re ≤ (k + r) * ‖v‖ := by
    apply Real.exp_le_exp.mp
    have hgrowth (n : ℕ) : ‖Z.orbitSum v n ω‖ ≤ K / ‖b‖ * Real.exp ((k + r) * ‖v‖) ^ n := by
      have he : B t (orbitShift ρ g v n) = Z.orbitSum v n ω * b := by
        rw [← ((hd t ht.le).2 _ (add_pos_of_pos_of_nonneg hN (by positivity)) _
          (hg.orbitShift v n)).tsum_eq, tsum_eq_single ω]
        · rw [hg.laplace_orbitShift, Representatives.orbitSum]
          unfold b
          ring
        · intro κ hκ
          by_cases hdκ : d t κ = 0
          · rw [hdκ, mul_zero]
          rw [hg.laplace_orbitShift, hz κ ((hd t ht.le).1.mem_toFinset.mpr hdκ) hκ,
            zero_mul, zero_mul]
      rw [div_mul_eq_mul_div, le_div_iff₀ hb, ← norm_mul, ← he]
      exact hK v n
    have hn := norm_le_of_pow_sum (fun w : W => Complex.exp (Z.z ω (ρ w v)))
      (Real.exp_pos _) hgrowth 1
    rw [map_one, Complex.norm_exp] at hn
    exact hn
  apply ContinuousLinearMap.opNorm_le_bound _ (add_nonneg h.growth h.width)
  intro v
  change ‖(Z.z ω v).re‖ ≤ _
  rw [Real.norm_eq_abs, abs_le']
  exact ⟨hv v, by simpa only [map_neg, Complex.neg_re, norm_neg] using hv (-v)⟩

/-- Add the finite support at radius zero to get a single strip for all radii. -/
theorem FiniteExpansion.strip (hd : FiniteExpansion Z B d) (h : PointwiseEstimate ρ B k r) :
    ∃ q : ℝ, 0 ≤ q ∧ ∀ t, 0 ≤ t → ∀ ω, d t ω ≠ 0 → ‖Complex.reCLM.comp (Z.z ω)‖ ≤ q := by
  obtain ⟨M, hM⟩ := ((hd 0 le_rfl).1.image (fun ω => ‖Complex.reCLM.comp (Z.z ω)‖)).bddAbove
  refine ⟨max M (k + r), (add_nonneg h.growth h.width).trans (le_max_right _ _), ?_⟩
  intro t ht ω hω
  rcases ht.eq_or_lt with rfl | ht
  · exact (hM ⟨ω, hω, rfl⟩).trans (le_max_left _ _)
  · exact (hd.bound h ht ω hω).trans (le_max_right _ _)

end Langlands.Stabilization.Ordinary.Spectral.Multiplier
