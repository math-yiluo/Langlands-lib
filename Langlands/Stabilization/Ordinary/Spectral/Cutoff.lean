import Langlands.Stabilization.Ordinary.Spectral.VerticalDecay
import Langlands.Stabilization.Ordinary.Spectral.Multiplier

/-! # Separation using invariant multipliers of controlled support -/

noncomputable section
set_option autoImplicit false

open MeasureTheory
open scoped ComplexConjugate ContDiff Convolution Pointwise Real RealInnerProductSpace

namespace Langlands.Stabilization.Ordinary.Spectral.Multiplier

variable {V W X Ω J Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {ρ : W → V ≃ₗᵢ[ℝ] V} {N M : ℝ} {f g : V → ℂ}

/-- The invariant smooth multipliers with support in the closed ball of radius `N`. -/
structure BoundedTest (ρ : W → V ≃ₗᵢ[ℝ] V) (N : ℝ) (f : V → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ f
  bound : ∀ v, f v ≠ 0 → ‖v‖ ≤ N
  invariant : ∀ w v, f (ρ w v) = f v

omit [MeasurableSpace V] [BorelSpace V] in
theorem BoundedTest.compact (hf : BoundedTest ρ N f) : HasCompactSupport f := by
  apply (isCompact_closedBall (0 : V) N).of_isClosed_subset (isClosed_tsupport f)
  apply closure_minimal _ Metric.isClosed_closedBall
  intro v hv
  simpa using hf.bound v hv

theorem BoundedTest.convolution (hf : BoundedTest ρ N f) (hg : BoundedTest ρ M g) :
    BoundedTest ρ (N + M) (f ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] g) := by
  refine ⟨hg.compact.contDiff_convolution_right _ hf.smooth.continuous.locallyIntegrable
    hg.smooth, ?_, ?_⟩
  · intro v hv
    obtain ⟨a, ha, b, hb, rfl⟩ := support_convolution_subset (f := f) (g := g)
      (μ := volume) (ContinuousLinearMap.mul ℝ ℂ) hv
    exact (norm_add_le a b).trans (add_le_add (hf.bound a ha) (hg.bound b hb))
  · intro w v
    rw [convolution_def, convolution_def, ← (ρ w).measurePreserving.integral_comp
      (ρ w).toHomeomorph.measurableEmbedding
      (fun t => ContinuousLinearMap.mul ℝ ℂ (f t) (g (ρ w v - t)))]
    simp only [← map_sub, hf.invariant, hg.invariant]

/-- The positive convolution powers have linearly growing support and realize
pointwise powers on the entire complex dual. -/
theorem BoundedTest.powers (hf : BoundedTest ρ N f) (m : ℕ) (hm : 0 < m) :
    ∃ g, BoundedTest ρ (m * N) g ∧ ∀ z, laplace g z = laplace f z ^ m := by
  induction m, hm using Nat.le_induction with
  | base => exact ⟨f, by simpa using hf, by simp⟩
  | succ m hm ih =>
    obtain ⟨g, hg, h⟩ := ih
    refine ⟨g ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] f, ?_, fun z => ?_⟩
    · simpa only [Nat.cast_succ, add_mul, one_mul] using hg.convolution hf
    · rw [laplace_convolution hg.smooth.continuous hg.compact hf.smooth.continuous hf.compact,
        h, pow_succ]

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] in
theorem twist_injective : Function.Injective (twist (V := V)) := by
  intro x y h
  have he (v : V) : ⟪v, x⟫ = ⟪v, y⟫ := by
    have hh := DFunLike.congr_fun h v
    rw [twist_apply, twist_apply] at hh
    exact mul_left_cancel₀ (by positivity : (2 : ℝ) * π ≠ 0)
      (Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero hh))
  exact ext_inner_left ℝ he

variable [Group W] [Fintype W] [MulAction W X] {ℓ : X → V →L[ℝ] ℂ}
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y] [BorelSpace Y]

/-- The Levi directions enter the parameter orbit of the chosen representative.
The group element need not vary measurably. -/
def AffineChart {W : Type*} [Group W] [MulAction W X] (ℓ : X → V →L[ℝ] ℂ) (s : Ω → X) (chart : Y → Ω)
    (z : V →L[ℝ] ℂ) (u : Y →ₗᵢ[ℝ] V) : Prop :=
  ∀ y, ∃ w : W, ℓ (w • s (chart y)) = z + twist (u y)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [MeasurableSpace Y] [BorelSpace Y] in
theorem AffineChart.finite {s : Ω → X} {chart : Y → Ω} {z : V →L[ℝ] ℂ} {u : Y →ₗᵢ[ℝ] V}
    (ha : AffineChart (W := W) ℓ s chart z u) (ν : Ω) : {y | chart y = ν}.Finite := by
  have hi : Function.Injective (fun y => z + twist (u y)) := fun _ _ h =>
    u.injective (twist_injective (add_left_cancel h))
  refine ((Set.finite_range (fun w : W => ℓ (w • s ν))).preimage hi.injOn).subset ?_
  intro y hy
  obtain ⟨w, hw⟩ := ha y
  exact ⟨w, by rw [← show chart y = ν from hy]; exact hw⟩

omit [MeasurableSpace Y] [BorelSpace Y] [Fintype W] in
theorem AffineChart.schwartz {s : Ω → X} {chart : Y → Ω} {z : V →L[ℝ] ℂ} {u : Y →ₗᵢ[ℝ] V}
    (ha : AffineChart (W := W) ℓ s chart z u) (hf : BoundedTest ρ N f)
    (heq : ∀ w x v, ℓ (w • x) (ρ w v) = ℓ x v) :
    ∃ b : SchwartzMap Y ℂ, ∀ y, b y = laplace f (ℓ (s (chart y))) := by
  obtain ⟨b, hb⟩ := laplace_restrict hf.smooth hf.compact u z
  refine ⟨b, fun y => ?_⟩
  obtain ⟨w, hw⟩ := ha y
  rw [hb, ← hw, ← laplace_comp f (ρ w) (heq w _)]
  exact congrArg (fun g => laplace g _) (funext (hf.invariant w))

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Fintype W] in
theorem im_norm_smul (ρ : W → V ≃ₗᵢ[ℝ] V)
    (heq : ∀ w x v, ℓ (w • x) (ρ w v) = ℓ x v) (w : W) (x : X) :
    ‖Complex.imCLM.comp (ℓ (w • x))‖ = ‖Complex.imCLM.comp (ℓ x)‖ := by
  have h (w : W) (x : X) :
      ‖Complex.imCLM.comp (ℓ x)‖ ≤ ‖Complex.imCLM.comp (ℓ (w • x))‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro v
    simpa only [ContinuousLinearMap.comp_apply, heq, LinearIsometryEquiv.norm_map] using
      (Complex.imCLM.comp (ℓ (w • x))).le_opNorm (ρ w v)
  exact le_antisymm (by simpa using h w⁻¹ (w • x)) (h w x)

/-- Separation by an infinitesimal character, given the global multiplier
estimate for invariant smooth tests and the affine Levi integral expansions.
The bound `U` is taken on the full strip beyond the cutoff. -/
theorem separate_of_estimate (ρ : W → V ≃ₗᵢ[ℝ] V)
    (heq : ∀ w x v, ℓ (w • x) (ρ w v) = ℓ x v)
    (hρ : ∀ a b v, ρ (a * b) v = ρ a (ρ b v))
    (hinj : Function.Injective ℓ)
    (hh : ∀ x, ∃ w : W, ∀ v, ℓ (w • x) v = -conj (ℓ x v))
    {r : ℝ} (hr : ∀ x, ‖Complex.reCLM.comp (ℓ x)‖ ≤ r)
    (s : Ω → X) (hs : ∀ i ν, (∃ w : W, w • s i = s ν) → i = ν)
    (hcover : ∀ x, ∃ i, ∃ w : W, w • s i = x)
    (μ : Measure Y) [NullSingletonClass μ]
    (c : Ω → ℂ) (D : J → Y → ℂ) (chart : J → Y → Ω)
    (hD : ∀ j, Integrable (D j) μ) (ha : ∀ j, ∃ z u, AffineChart (W := W) ℓ s (chart j) z u)
    (A : ℝ → Finset Ω) (B : ℝ → Finset J)
    (hA : ∀ i, c i ≠ 0 → ∀ R, ‖Complex.imCLM.comp (ℓ (s i))‖ ≤ R → i ∈ A R)
    {C k : ℝ} (hk : 0 < k)
    (hest : ∀ R : ℝ, 0 < R → ∀ N : ℝ, 0 < N → ∀ f, BoundedTest ρ N f →
      ∀ U : ℝ, 0 < U → (∀ x, R ≤ ‖Complex.imCLM.comp (ℓ x)‖ → ‖laplace f (ℓ x)‖ ≤ U) →
      ‖(∑ i ∈ A R, c i * laplace f (ℓ (s i))) -
        ∑ j ∈ B R, ∫ y, D j y * laplace f (ℓ (s (chart j y))) ∂μ‖ ≤ C * Real.exp (k * N) * U)
    (ν : Ω) : c ν = 0 := by
  by_contra hn
  have hr' (x : X) (v : V) : (ℓ x v).re ≤ r * ‖v‖ := by
    exact (le_abs_self _).trans (((Complex.reCLM.comp (ℓ x)).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hr x) (norm_nonneg v)))
  obtain ⟨f, hf, hc, hi, β, hβ, hb, ht⟩ :=
    exists_laplace_peak ρ heq hρ hinj hh hr' (s ν)
  obtain ⟨M, hM⟩ := (show IsCompact (tsupport f) from hc).bddAbove_image
    continuous_norm.continuousOn
  let N := max M 1
  have hN : 0 < N := zero_lt_one.trans_le (le_max_right _ _)
  have htest : BoundedTest ρ N f :=
    ⟨hf, fun v hv => (hM ⟨v, subset_closure hv, rfl⟩).trans (le_max_left _ _), hi⟩
  apply hn
  refine separate (μ := μ) (β := fun i => laplace f (ℓ (s i))) (D := D) (chart := chart)
    (fun i => ‖Complex.imCLM.comp (ℓ (s i))‖) ?_ ?_ ?_ A B (hA ν hn) hD ?_ ?_
    (C := C) (mul_pos hk hN) ?_
  · rw [hβ, (ht _).mpr ⟨1, one_smul _ _⟩, Complex.ofReal_one]
  · intro i hi
    rw [hβ, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hb _).1]
    exact lt_of_le_of_ne (hb _).2 (fun h => hi (hs i ν ((ht _).mp h)))
  · intro ε hε
    obtain ⟨R, hR⟩ := laplace_tail hf hc r ε hε
    exact ⟨R, fun i => hR _ (hr (s i))⟩
  · intro j
    obtain ⟨z, u, h⟩ := ha j
    obtain ⟨b, hb⟩ := h.schwartz htest heq
    exact (show Continuous (fun y => laplace f (ℓ (s (chart j y)))) from
      (funext hb : (⇑b) = _) ▸ b.continuous).aestronglyMeasurable
  · intro j
    obtain ⟨z, u, h⟩ := ha j
    exact h.finite ν
  · intro R hR m hm U hU hu
    obtain ⟨g, hg, he⟩ := htest.powers m hm
    have h := hest R hR (m * N) (by positivity) g hg U hU (by
      intro x hx
      obtain ⟨i, w, rfl⟩ := hcover x
      rw [im_norm_smul ρ heq] at hx
      rw [he, ← laplace_comp f (ρ w) (heq w _), show f ∘ ρ w = f from funext (hi w)]
      exact hu i hx)
    simpa only [discrete, levi, he, show k * (m * N) = m * (k * N) by ring] using h

end Langlands.Stabilization.Ordinary.Spectral.Multiplier
