import Langlands.Stabilization.Ordinary.Spectral.Cutoff

/-! # Invariant multipliers on the entire Hermitian strip -/

noncomputable section
set_option autoImplicit false

open MeasureTheory
open scoped ComplexConjugate ContDiff

namespace Langlands.Stabilization.Ordinary.Spectral.Multiplier

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Group W] (ρ : W →* V ≃ₗᵢ[ℝ] V) (r : ℝ)

/-- The Hermitian parameters with a uniform upper bound on the real part
on the unit ball, expressed homogeneously. -/
structure HermitianStrip where
  z : V →L[ℝ] ℂ
  bound : ∀ v, (z v).re ≤ r * ‖v‖
  hermitian : ∃ w : W, ∀ v, z (ρ w v) = -conj (z v)

namespace HermitianStrip

variable {ρ r}

theorem injective : Function.Injective (z (ρ := ρ) (r := r)) := by
  rintro ⟨x, _, _⟩ ⟨y, _, _⟩ (h : x = y)
  cases h
  rfl

private def act (w : W) (x : HermitianStrip ρ r) : HermitianStrip ρ r where
  z := x.z.comp (ρ w).symm.toContinuousLinearEquiv.toContinuousLinearMap
  bound v := by
    change (x.z ((ρ w).symm v)).re ≤ _
    simpa only [LinearIsometryEquiv.norm_map] using x.bound ((ρ w).symm v)
  hermitian := by
    obtain ⟨a, ha⟩ := x.hermitian
    refine ⟨w * a * w⁻¹, fun v => ?_⟩
    change x.z ((ρ w).symm (ρ (w * a * w⁻¹) v)) = -conj (x.z ((ρ w).symm v))
    simpa only [map_mul, map_inv, LinearIsometryEquiv.coe_mul, LinearIsometryEquiv.coe_inv,
      Function.comp_apply, LinearIsometryEquiv.symm_apply_apply] using
      ha ((ρ w).symm v)

instance : MulAction W (HermitianStrip ρ r) where
  smul := act
  one_smul x := by
    apply injective
    apply ContinuousLinearMap.ext
    intro v
    change x.z ((ρ 1).symm v) = x.z v
    rw [map_one]
    rfl
  mul_smul a b x := by
    apply injective
    apply ContinuousLinearMap.ext
    intro v
    change x.z ((ρ (a * b)).symm v) = x.z ((ρ b).symm ((ρ a).symm v))
    rw [map_mul]
    rfl

theorem smul_apply (w : W) (x : HermitianStrip ρ r) (v : V) :
    (w • x).z v = x.z ((ρ w).symm v) := rfl

theorem equivariant (w : W) (x : HermitianStrip ρ r) (v : V) :
    (w • x).z (ρ w v) = x.z v := by rw [smul_apply, LinearIsometryEquiv.symm_apply_apply]

theorem conj_mem (x : HermitianStrip ρ r) :
    ∃ w : W, ∀ v, (w • x).z v = -conj (x.z v) := by
  obtain ⟨w, hw⟩ := x.hermitian
  exact ⟨w⁻¹, fun v => by rw [smul_apply, map_inv]; exact hw v⟩

theorem norm_re_le (x : HermitianStrip ρ r) (hr : 0 ≤ r) :
    ‖Complex.reCLM.comp x.z‖ ≤ r := by
  apply ContinuousLinearMap.opNorm_le_bound _ hr
  intro v
  change ‖(x.z v).re‖ ≤ _
  rw [Real.norm_eq_abs, abs_le']
  exact ⟨x.bound v, by simpa only [map_neg, Complex.neg_re, norm_neg] using x.bound (-v)⟩

variable [Fintype W] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- A single finite-radius invariant test peaks precisely on the orbit
of the specified parameter, uniformly bounded by one on the strip. -/
theorem peak (x : HermitianStrip ρ r) :
    ∃ N : ℝ, 0 < N ∧ ∃ f : V → ℂ, BoundedTest ρ N f ∧
      laplace f x.z = 1 ∧ (∀ y : HermitianStrip ρ r, ‖laplace f y.z‖ ≤ 1) ∧
      ∀ y : HermitianStrip ρ r, (¬ ∃ w : W, w • y = x) → ‖laplace f y.z‖ < 1 := by
  obtain ⟨f, hf, hc, hi, β, hβ, hb, ht⟩ :=
    exists_laplace_peak ρ equivariant (fun a b v => by rw [map_mul]; rfl)
      injective conj_mem (fun y => y.bound) x
  obtain ⟨M, hM⟩ := (show IsCompact (tsupport f) from hc).bddAbove_image
    continuous_norm.continuousOn
  refine ⟨max M 1, zero_lt_one.trans_le (le_max_right _ _), f,
    ⟨hf, fun v hv => (hM ⟨v, subset_closure hv, rfl⟩).trans (le_max_left _ _), hi⟩, ?_, ?_, ?_⟩
  · rw [hβ, (ht _).mpr ⟨1, one_smul _ _⟩, Complex.ofReal_one]
  · intro y
    rw [hβ, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hb y).1]
    exact (hb y).2
  · intro y h
    rw [hβ, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hb y).1]
    exact lt_of_le_of_ne (hb y).2 (fun he => h ((ht y).mp he))

omit [Fintype W] in
/-- One imaginary cutoff works simultaneously for all positive convolution
powers, with a geometric bound on their transforms. -/
theorem powers_tail (hr : 0 ≤ r) {f : V → ℂ} {N : ℝ} (hf : BoundedTest ρ N f)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ R : ℝ, ∀ n : ℕ, 0 < n → ∃ g : V → ℂ, BoundedTest ρ (n * N) g ∧
      (∀ z, laplace g z = laplace f z ^ n) ∧
      ∀ y : HermitianStrip ρ r, R ≤ ‖Complex.imCLM.comp y.z‖ → ‖laplace g y.z‖ ≤ δ ^ n := by
  obtain ⟨R, hR⟩ := laplace_tail hf.smooth hf.compact r δ hδ
  refine ⟨R, fun n hn => ?_⟩
  obtain ⟨g, hg, he⟩ := hf.powers n hn
  refine ⟨g, hg, he, fun y hy => ?_⟩
  rw [he, norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hR y.z (y.norm_re_le hr) hy) n

end HermitianStrip
end Langlands.Stabilization.Ordinary.Spectral.Multiplier
