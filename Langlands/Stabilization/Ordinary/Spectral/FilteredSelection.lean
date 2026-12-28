import Langlands.Stabilization.Ordinary.Spectral.RecursiveSeparation

/-! # Exact separation of finitely many Hermitian orbits -/

noncomputable section
set_option autoImplicit false

open MeasureTheory
open scoped Convolution Classical

namespace Langlands.Stabilization.Ordinary.Spectral

variable {V W Ω : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

namespace Multiplier

/-- Insert a factor `laplace a - b` in a Fourier–Laplace transform. -/
def orbitFactor (a : V → ℂ) (b : ℂ) (g : V → ℂ) : V → ℂ :=
  fun v => (a ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] g) v - b * g v

/-- Multiply the transform of `g` by the difference between the transform of `a`
and a constant. The support increases by at most the radius of `a`. -/
theorem BoundedTest.convolution_sub {ρ : W → V ≃ₗᵢ[ℝ] V} {M N : ℝ} {a g : V → ℂ}
    (ha : BoundedTest ρ M a) (hg : BoundedTest ρ N g) (hM : 0 ≤ M) (b : ℂ) :
    BoundedTest ρ (M + N) (orbitFactor a b g) ∧
      ∀ z, laplace (orbitFactor a b g) z = (laplace a z - b) * laplace g z := by
  unfold orbitFactor
  let p := a ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] g
  have hp : BoundedTest ρ (M + N) p := ha.convolution hg
  change BoundedTest ρ (M + N) (fun v => p v - b * g v) ∧ _
  refine ⟨⟨hp.smooth.sub (contDiff_const.mul hg.smooth), ?_, ?_⟩, ?_⟩
  · intro v hv
    by_cases h : p v = 0
    · exact (hg.bound v (fun he => hv (by rw [h, he, mul_zero, sub_zero]))).trans
        (le_add_of_nonneg_left hM)
    exact hp.bound v h
  · intro w v
    rw [hp.invariant, hg.invariant]
  · intro z
    have h := laplace_integrable hg.smooth.continuous hg.compact z
    calc
      _ = laplace p z - b * laplace g z := by
        simp only [laplace, mul_sub, mul_left_comm _ b]
        rw [integral_sub (laplace_integrable hp.smooth.continuous hp.compact z)
          (h.const_mul b), integral_const_mul]
      _ = _ := by
        rw [sub_mul, show laplace p z = _ from laplace_convolution ha.smooth.continuous
          ha.compact hg.smooth.continuous hg.compact z]

end Multiplier

open Multiplier

namespace DiscretePowers.Representatives

variable [Group W] [Fintype W] {ρ : W →* V ≃ₗᵢ[ℝ] V} (Z : Representatives ρ Ω)

/-- A smooth compactly supported invariant multiplier which retains `ω` and
annihilates every other orbit in `s`. No common strip for all labels is needed. -/
theorem finite_filter (ω : Ω) (s : Finset Ω) :
    ∃ N : ℝ, 0 < N ∧ ∃ g, BoundedTest ρ N g ∧ laplace g (Z.z ω) ≠ 0 ∧
      ∀ κ ∈ s, κ ≠ ω → laplace g (Z.z κ) = 0 := by
  have bound (κ : Ω) (r : ℝ) (hr : ‖Complex.reCLM.comp (Z.z κ)‖ ≤ r) (v : V) :
      (Z.z κ v).re ≤ r * ‖v‖ :=
    (le_abs_self _).trans (((Complex.reCLM.comp (Z.z κ)).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right hr (norm_nonneg v)))
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨N, hN, g, hg, hone, _⟩ := (Z.point ω _ (bound ω _ le_rfl)).peak
    exact ⟨N, hN, g, hg, hone.trans_ne one_ne_zero, by simp⟩
  | @insert κ s _ ih =>
    by_cases hκ : κ = ω
    · simpa [hκ] using ih
    obtain ⟨N, hN, g, hg, hω, hs⟩ := ih
    let r := max ‖Complex.reCLM.comp (Z.z κ)‖ ‖Complex.reCLM.comp (Z.z ω)‖
    let x := Z.point ω r (bound ω r (le_max_right _ _))
    let y := Z.point κ r (bound κ r (le_max_left _ _))
    obtain ⟨M, hM, a, ha, hone, _, hlt⟩ := x.peak
    have hne : laplace a (Z.z ω) ≠ laplace a (Z.z κ) := by
      intro he
      have h : ‖laplace a (Z.z κ)‖ < 1 := hlt y fun hy => hκ (Z.eq_of_orbit hy)
      rw [← he, show laplace a (Z.z ω) = 1 from hone, norm_one] at h
      exact lt_irrefl _ h
    obtain ⟨hf, ht⟩ := ha.convolution_sub hg hM.le (laplace a (Z.z κ))
    refine ⟨M + N, add_pos hM hN, _, hf, ?_, ?_⟩
    · rw [ht]
      exact mul_ne_zero (sub_ne_zero.mpr hne) hω
    · intro i hi hiω
      rw [ht]
      rcases Finset.mem_insert.mp hi with rfl | his
      · rw [sub_self, zero_mul]
      · rw [hs i his hiω, mul_zero]

end DiscretePowers.Representatives

end Langlands.Stabilization.Ordinary.Spectral
