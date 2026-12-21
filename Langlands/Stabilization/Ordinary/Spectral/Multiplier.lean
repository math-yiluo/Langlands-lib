import Langlands.Stabilization.Ordinary.Spectral.Torus

/-! # Separating one infinitesimal character by multiplier powers -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Topology

namespace Langlands.Stabilization.Ordinary.Spectral.Multiplier

variable {Ω J Y : Type*}

/-- A finite truncation of the discrete expression for the `m`-th multiplier power. -/
def discrete (c β : Ω → ℂ) (s : Finset Ω) (m : ℕ) : ℂ := ∑ ω ∈ s, c ω * β ω ^ m

theorem discrete_limit {ν : Ω} {s : Finset Ω} {β : Ω → ℂ} (hν : ν ∈ s)
    (hone : β ν = 1) (hlt : ∀ ω, ω ≠ ν → ‖β ω‖ < 1) (c : Ω → ℂ) :
    Tendsto (discrete c β s) atTop (𝓝 (c ν)) := by
  classical
  have h := tendsto_finsetSum (f := fun ω (m : ℕ) => c ω * β ω ^ m)
    (a := fun ω => if ω = ν then c ω else 0) s (x := atTop)
  rw [Finset.sum_ite_eq', ite_eq_left hν] at h
  apply h
  intro ω _
  by_cases he : ω = ν
  · subst ω; simp [hone]
  · simpa [he] using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (hlt ω he)).const_mul (c ω)

/-- An injective parameterization followed by passage to finite orbits has finite
fibres. `orbit` lists the representatives of the target orbit. -/
theorem finite_fibre {X W : Type*} [Finite W] (q : X → Ω) (z : Y → X)
    (hz : Function.Injective z) (ν : Ω) (orbit : W → X)
    (h : ∀ x, q x = ν → ∃ w, orbit w = x) : {y | q (z y) = ν}.Finite :=
  ((Set.finite_range orbit).preimage hz.injOn).subset fun y hy => h (z y) hy

variable [MeasurableSpace Y] {μ : Measure Y}

/-- The finite sum of proper Levi integrals, with constant coefficients absorbed
into the densities. -/
def levi (μ : Measure Y) (D : J → Y → ℂ) (chart : J → Y → Ω) (β : Ω → ℂ)
    (s : Finset J) (m : ℕ) : ℂ := ∑ j ∈ s, ∫ y, D j y * β (chart j y) ^ m ∂μ

/-- Vanishing of the continuous side. Only the target fibre needs to be null. -/
theorem levi_limit {ν : Ω} {β : Ω → ℂ} (hlt : ∀ ω, ω ≠ ν → ‖β ω‖ < 1)
    {D : J → Y → ℂ} {chart : J → Y → Ω} {s : Finset J}
    (hD : ∀ j ∈ s, Integrable (D j) μ)
    (hm : ∀ j ∈ s, AEStronglyMeasurable (fun y => β (chart j y)) μ)
    (hnull : ∀ j ∈ s, μ {y | chart j y = ν} = 0) : Tendsto (levi μ D chart β s) atTop (𝓝 0) := by
  have h := tendsto_finsetSum (f := fun j (m : ℕ) => ∫ y, D j y * β (chart j y) ^ m ∂μ)
    (a := fun _ => (0 : ℂ)) s (x := atTop)
  rw [Finset.sum_const_zero] at h
  refine h fun j hj => integral_mul_pow_tendsto_zero (hD j hj) (hm j hj) ?_
  have hae : ∀ᵐ y ∂μ, chart j y ≠ ν := by simpa only [ae_iff, not_not] using hnull j hj
  exact hae.mono fun y hy => hlt _ hy

/-- A tail bound at convolution radius proportional to `m` beats the growth
factor once the multiplier on the tail is bounded by `exp (-2 * b)`. -/
theorem error_limit {C b : ℝ} (hb : 0 < b) {err : ℕ → ℂ}
    (herr : ∀ m : ℕ, 0 < m → ‖err m‖ ≤ C * Real.exp (m * b) * Real.exp (-2 * b) ^ m) :
    Tendsto err atTop (𝓝 0) := by
  have hg := (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos (-b)).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hb))).const_mul C
  rw [mul_zero] at hg
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hg
  filter_upwards [eventually_gt_atTop 0] with m hm
  refine (herr m hm).trans_eq ?_
  rw [Real.exp_nat_mul, mul_assoc, ← mul_pow, ← Real.exp_add]
  congr 3
  ring

/-- The limit argument of Proposition 4.2. The multiplier estimate is required for
any positive upper bound on the tail, for the same multiplier at all cutoffs. -/
theorem separate [NullSingletonClass μ] {ν : Ω} {β c : Ω → ℂ} (height : Ω → ℝ)
    (hone : β ν = 1) (hlt : ∀ ω, ω ≠ ν → ‖β ω‖ < 1)
    (hdecay : ∀ ε : ℝ, 0 < ε → ∃ R, ∀ ω, R ≤ height ω → ‖β ω‖ ≤ ε)
    (A : ℝ → Finset Ω) (B : ℝ → Finset J) (hν : ∀ R, height ν ≤ R → ν ∈ A R)
    {D : J → Y → ℂ} {chart : J → Y → Ω}
    (hD : ∀ j, Integrable (D j) μ) (hm : ∀ j, AEStronglyMeasurable (fun y => β (chart j y)) μ)
    (hf : ∀ j, {y | chart j y = ν}.Finite)
    {C b : ℝ} (hb : 0 < b)
    (hest : ∀ R : ℝ, 0 < R → ∀ m : ℕ, 0 < m → ∀ U : ℝ, 0 < U →
      (∀ ω, R ≤ height ω → ‖β ω ^ m‖ ≤ U) →
      ‖discrete c β (A R) m - levi μ D chart β (B R) m‖ ≤ C * Real.exp (m * b) * U) :
    c ν = 0 := by
  obtain ⟨R₀, hR₀⟩ := hdecay _ (Real.exp_pos (-2 * b))
  let R := max (max R₀ (height ν)) 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hd := discrete_limit (hν R ((le_max_right _ _).trans (le_max_left _ _))) hone hlt c
  have hl := levi_limit (μ := μ) (s := B R) (D := D) (chart := chart) hlt
    (fun j _ => hD j) (fun j _ => hm j) (fun j _ => (hf j).measure_zero μ)
  have h := hd.sub hl
  rw [sub_zero] at h
  refine tendsto_nhds_unique h (error_limit (C := C) hb fun m hm' => ?_)
  refine hest R hR m hm' _ (pow_pos (Real.exp_pos _) _) fun ω hω => ?_
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hR₀ ω ((le_max_left _ _).trans
    ((le_max_left _ _).trans hω))) m

end Langlands.Stabilization.Ordinary.Spectral.Multiplier
