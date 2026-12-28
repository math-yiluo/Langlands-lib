import Langlands.Stabilization.Ordinary.Spectral.RecursiveSeparation

/-! # Truncated selection with an additional fixed multiplier -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

open Filter MeasureTheory
open scoped Convolution SchwartzMap Topology

namespace Langlands.Stabilization.Ordinary.Spectral.Multiplier

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Group W]
  {ρ : W →* V ≃ₗᵢ[ℝ] V} [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {r k τ : ℝ} {x : HermitianStrip ρ r} (A : Selection x k) {g : V → ℂ} {L : ℝ}

/-- Convolve each test realizing a power of the peak with the same multiplier. -/
def Selection.filteredPower (g : V → ℂ) (n : ℕ) : V → ℂ :=
  g ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] A.power n

/-- Convolution with a fixed test changes the constant in a tail estimate,
without changing its exponential rate or the cutoff. -/
theorem Selection.error_filtered (hk : 0 < k) {R C : ℝ} (hR : A.cutoff ≤ R)
    (err : (V → ℂ) → ℂ)
    (hest : ∀ N : ℝ, 0 < N → ∀ a, BoundedTest ρ N a → ∀ U : ℝ, 0 < U →
      (∀ y : HermitianStrip ρ r, R ≤ ‖Complex.imCLM.comp y.z‖ → ‖laplace a y.z‖ ≤ U) →
      ‖err a‖ ≤ C * Real.exp (k * N) * U)
    (hL : 0 < L) (hg : BoundedTest ρ L g) :
    Tendsto (fun n => err (A.filteredPower g n)) atTop (𝓝 0) := by
  obtain ⟨b, hb⟩ := transforms_bounded (ℓ := fun y : HermitianStrip ρ r => y.z)
    (r := r) (a := fun y => laplace g y.z) (fun y => y.bound)
    ⟨g, hg.smooth, hg.compact, fun _ => rfl⟩
  let T := max b 1
  have hT : 0 < T := zero_lt_one.trans_le (le_max_right _ _)
  refine A.error hk hR (C := C * Real.exp (k * L) * T)
    (fun a => err (g ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] a)) ?_
  intro N hN a ha U hU hu
  refine (hest _ (add_pos hL hN) _ (hg.convolution ha) _ (mul_pos hT hU) ?_).trans_eq ?_
  · intro y hy
    rw [laplace_convolution hg.smooth.continuous hg.compact ha.smooth.continuous ha.compact,
      norm_mul]
    exact mul_le_mul ((hb y).trans (le_max_left _ _)) (hu y hy) (norm_nonneg _) hT.le
  · rw [mul_add, Real.exp_add]
    ring

variable [Finite W]

/-- Absorb the restriction of the fixed multiplier in the Fourier density. -/
theorem LeviFamily.filtered_limit {Y I : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] [Nontrivial Y]
    (M : LeviFamily ρ r Y) (s : Finset I) (c : I → ℂ) (F : I → Y → ℂ)
    (hF : ∀ i ∈ s, ∃ f : 𝓢(Y, ℂ), ∀ y, f y = F i y) (hg : BoundedTest ρ L g) :
    Tendsto (fun n => M.atZero s c F (A.filteredPower g n))
      atTop (𝓝 0) := by
  obtain ⟨D, hD⟩ := exists_heightDensity s c F hF
  obtain ⟨β, hβ⟩ := M.schwartz hg
  have hint : Integrable (fun y => D y * M.restriction g y) := by
    rw [← hβ]
    exact (SchwartzMap.pairing (.mul ℂ ℂ) D β).integrable
  apply (M.integral_limit A hint).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have ha := A.bounded n hn
  rw [Selection.filteredPower, M.atZero_eq s c F D hD (hg.convolution ha)]
  simp only [LeviFamily.restriction, laplace_convolution hg.smooth.continuous hg.compact
    ha.smooth.continuous ha.compact, mul_assoc]

/-- At one sufficiently large cutoff, the retained radii work for every fixed
multiplier, even one chosen using those radii. -/
theorem LeviEstimate.filtered_limit {B : ℝ → (V → ℂ) → ℂ}
    (h : LeviEstimate ρ r k τ B) (hk : 0 < k) :
    ∃ S : Finset ℝ, τ ∈ S ∧ (∀ t ∈ S, 0 ≤ t) ∧ ∀ L : ℝ, 0 < L → ∀ g,
      BoundedTest ρ L g → Tendsto (fun n => ∑ a ∈ S,
        B a (A.filteredPower g n)) atTop (𝓝 0) := by
  obtain ⟨R, hR, S, hτ, hS, C, J, Y, _, _, _, _, _, _, I, s, M, t, c, F, hF, he⟩ :=
    ((eventually_ge_atTop A.cutoff).and h).exists
  refine ⟨S, hτ, hS, ?_⟩
  intro L hL g hg
  have herr := A.error_filtered hk hR
    (fun a => (∑ b ∈ S, B b a) - ∑ j ∈ s, (M j).atZero (t j) (c j) (F j) a) he hL hg
  have hl := tendsto_finsetSum s fun j hj =>
    (M j).filtered_limit A (t j) (c j) (F j) (hF j hj) hg
  simpa only [Finset.sum_const_zero, sub_add_cancel, zero_add] using herr.add hl

end Langlands.Stabilization.Ordinary.Spectral.Multiplier
