import Langlands.Stabilization.Ordinary.Spectral.LatticeSmoothing
import Langlands.HarmonicAnalysis.TorusFourierDecay

/-! # Fourier coefficients on local height lattices -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Module
open Langlands.Plancherel Langlands.HarmonicAnalysis.TorusFourier

namespace Langlands.Stabilization.Ordinary.Spectral

variable {E : Type*} [NormedAddCommGroup E] {L R : Submodule ℤ E}
  {J : Type*} [Fintype J]

/-- The height coefficient at `X` uses the character of exponent `-X`. -/
def heightCoeff (b : Basis J ℤ L) (μ : Measure (J → Circle)) (f : (J → Circle) → ℂ)
    (X : L) : ℂ :=
  torusFourierCoeff μ f (-b.equivFun X)

private theorem height_le (b : Basis J ℤ L) (X : L) :
    1 + ‖X‖ ≤ (1 + ‖-b.equivFun X‖) * (1 + ∑ j, ‖b j‖) := by
  have h : ‖X‖ ≤ ‖b.equivFun X‖ * ∑ j, ‖b j‖ := by
    calc
      ‖X‖ = ‖∑ j, b.equivFun X j • b j‖ := by rw [b.sum_equivFun]
      _ ≤ ∑ j, ‖b.equivFun X j • b j‖ := norm_sum_le _ _
      _ ≤ ∑ j, ‖b.equivFun X‖ * ‖b j‖ :=
        Finset.sum_le_sum fun j _ => (norm_zsmul_le _ _).trans
          (mul_le_mul_of_nonneg_right (norm_le_pi_norm _ _) (norm_nonneg _))
      _ = _ := (Finset.mul_sum _ _ _).symm
  rw [norm_neg]
  linarith [norm_nonneg (b.equivFun X), Finset.sum_nonneg (s := Finset.univ)
    (fun j _ => norm_nonneg (b j))]

/-- Smoothness on the unitary twist torus implies rapid decay in the ambient
norm of the height lattice, for any choice of its integral basis. -/
theorem rapid_heightCoeff (b : Basis J ℤ L) (μ : Measure (J → Circle))
    [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] {f : (J → Circle) → ℂ}
    (hf : IsSmoothFiniteTorusFunction f) : Rapid (heightCoeff b μ f) := by
  classical
  intro k
  obtain ⟨A, hA⟩ := exists_norm_le_of_isSmooth hf
  choose B hB using fun j =>
    exists_norm_le_of_isSmooth (isSmoothFiniteTorusFunction_iterate_torusPartialDeriv hf j k)
  let M := |A| + ∑ j, |B j|
  have hm : ∀ z, ‖f z‖ ≤ M := fun z =>
    (hA z).trans ((le_abs_self A).trans (le_add_of_nonneg_right (by positivity)))
  have hd : ∀ j z, ‖(torusPartialDeriv j)^[k] f z‖ ≤ M := by
    intro j z
    apply (hB j z).trans
    apply (le_abs_self _).trans
    exact (Finset.single_le_sum (f := fun i => |B i|) (fun i _ => abs_nonneg _)
      (Finset.mem_univ j)).trans (le_add_of_nonneg_left (abs_nonneg A))
  refine ⟨2 ^ k * (1 + Fintype.card J : ℝ) * (M * μ.real Set.univ) *
    (1 + ∑ j, ‖b j‖) ^ k, fun X => ?_⟩
  rw [mul_comm ‖_‖]
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (height_le b X) k) (norm_nonneg _)).trans
  rw [mul_pow, mul_right_comm]
  exact mul_le_mul_of_nonneg_right
    (one_add_norm_pow_mul_norm_torusFourierCoeff_le μ hf k hm hd _) (by positivity)

/-- Evaluate a coefficient on a second height lattice by extension by zero in
the common ambient space followed by restriction. -/
def changeHeightLattice (L : Submodule ℤ E) (a : R → ℂ) (X : L) : ℂ := by
  classical
  exact if h : (X : E) ∈ R then a ⟨X, h⟩ else 0

theorem Rapid.change {a : R → ℂ} (ha : Rapid a) (L : Submodule ℤ E) :
    Rapid (changeHeightLattice L a) := by
  intro k
  obtain ⟨C, hC⟩ := ha k
  refine ⟨max C 0, fun X => ?_⟩
  unfold changeHeightLattice
  split
  · next h => exact (hC ⟨X, h⟩).trans (le_max_left _ _)
  · simp

/-- The elliptic character transfer sum can involve several different
height lattices, with no pairwise inclusions required. -/
theorem rapid_transfer {I : Type*} (s : Finset I) (c : I → ℂ)
    {R : I → Submodule ℤ E} {a : ∀ i, R i → ℂ} (ha : ∀ i ∈ s, Rapid (a i))
    (L : Submodule ℤ E) :
    Rapid (fun X => ∑ i ∈ s, c i * changeHeightLattice L (a i) X) :=
  Rapid.sum s c (fun i hi => (ha i hi).change L)

end Langlands.Stabilization.Ordinary.Spectral
