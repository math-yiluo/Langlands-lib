import Langlands.Stabilization.Ordinary.Spectral.LatticeSmoothing
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-! # Fourier density for the proper Levi terms -/

noncomputable section
set_option autoImplicit false

open MeasureTheory
open scoped SchwartzMap FourierTransform RealInnerProductSpace Real

namespace Langlands.Stabilization.Ordinary.Spectral

variable {I V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Inverse Fourier transform of the finite weighted sum of the height functions. -/
def heightDensity (s : Finset I) (a : I → ℂ) (f : I → 𝓢(V, ℂ)) : 𝓢(V, ℂ) :=
  𝓕⁻ (∑ i ∈ s, a i • f i)

theorem heightDensity_apply (s : Finset I) (a : I → ℂ) (f : I → 𝓢(V, ℂ)) (ξ : V) :
    heightDensity s a f ξ = ∫ x, Complex.exp ((↑(2 * π * ⟪x, ξ⟫) * Complex.I)) *
      (∑ i ∈ s, a i * f i x) := by
  simp only [heightDensity, SchwartzMap.fourierInv_coe, Real.fourierInv_eq', sum_apply,
    smul_apply, smul_eq_mul]

/-- Evaluate a multiplier at height zero. This is a bilinear Fourier identity,
without complex conjugation. -/
theorem integral_heightDensity (s : Finset I) (a : I → ℂ) (f : I → 𝓢(V, ℂ))
    (β : 𝓢(V, ℂ)) :
    ∑ i ∈ s, a i * ∫ y, f i (-y) * 𝓕 β y = ∫ ξ, heightDensity s a f ξ * β ξ := by
  rw [heightDensity, SchwartzMap.integral_fourierInv_mul_eq]
  simp only [sum_apply, smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]
  have hint (i : I) (_ : i ∈ s) : Integrable (fun x => a i * (f i x * 𝓕⁻ β x)) := by
    have h : Integrable (fun x => f i x * 𝓕⁻ β x) :=
      (SchwartzMap.pairing (.mul ℂ ℂ) (f i) (𝓕⁻ β)).integrable
    exact h.const_mul _
  rw [integral_finsetSum s hint]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_const_mul, ← integral_neg_eq_self (fun y => f i (-y) * 𝓕 β y)]
  simp only [neg_neg]
  rfl

/-- If a height expansion restricts to Schwartz functions, a single Schwartz density
works simultaneously for all multipliers. -/
theorem exists_heightDensity (s : Finset I) (a : I → ℂ) (F : I → V → ℂ)
    (hF : ∀ i ∈ s, ∃ f : 𝓢(V, ℂ), ∀ x, f x = F i x) :
    ∃ D : 𝓢(V, ℂ), ∀ β : 𝓢(V, ℂ),
      ∑ i ∈ s, a i * ∫ y, F i (-y) * 𝓕 β y = ∫ ξ, D ξ * β ξ := by
  classical
  choose f hf using hF
  let g (i : I) : 𝓢(V, ℂ) := if h : i ∈ s then f i h else 0
  refine ⟨heightDensity s a g, fun β => ?_⟩
  rw [← integral_heightDensity]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [g, dite_eq_left hi, hf i hi]

section Lattice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {J : Type*} {L : J → Submodule ℤ E} [∀ j, DiscreteTopology (L j)]

/-- The height functions may be finite sums over places of smoothed lattice data,
restricted to the real subspace paired with the proper Levi parameters. -/
theorem exists_heightDensity_of_lattice (s : Finset I) (t : Finset J) (a : I → ℂ)
    (P : J → E →L[ℝ] E) (u : V →ₗᵢ[ℝ] E) (g : I → J → 𝓢(E, ℂ))
    (c : I → ∀ j, L j → ℂ) (hc : ∀ i ∈ s, ∀ j, Rapid (c i j)) :
    ∃ D : 𝓢(V, ℂ), ∀ β : 𝓢(V, ℂ),
      ∑ i ∈ s, a i * ∫ y : V,
        (∑ j ∈ t, ∑' z : L j, c i j z * g i j (u (-y) - P j z)) * 𝓕 β y =
        ∫ ξ, D ξ * β ξ := by
  apply exists_heightDensity s a
    (fun i x => ∑ j ∈ t, ∑' z : L j, c i j z * g i j (u x - P j z))
  intro i hi
  choose h hh using fun j => (hc i hi j).smooth (P j) (g i j)
  let r := SchwartzMap.compCLMOfAntilipschitz (F := ℂ) ℝ
    (g := u.toContinuousLinearMap) (by fun_prop) u.isometry.antilipschitzWith
  refine ⟨r (∑ j ∈ t, h j), fun x => ?_⟩
  change (∑ j ∈ t, h j) (u x) = _
  simp only [sum_apply, hh]

end Lattice

end Langlands.Stabilization.Ordinary.Spectral
