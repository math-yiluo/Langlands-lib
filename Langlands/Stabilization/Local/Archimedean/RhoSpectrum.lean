import Langlands.Stabilization.Local.WeightedReal.HeightFourier
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # The spectral coefficient of rational theta (MW IX.5.7)

Restriction to the imaginary axis is used to model the coefficient space `U`. The twist
parameter `t` stands for `2πi` times the covector dual to `t`. -/

noncomputable section

open Langlands.Stabilization.Local.WeightedReal Classical
open scoped FourierTransform SchwartzMap TensorProduct

namespace Langlands.Stabilization.Local.Archimedean

universe u v w x

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {D : Type v} [AddCommGroup D] [Module ℂ D] {M : Type w} [AddCommGroup M] [Module ℂ M]
  {G : Type x} [AddCommGroup G] [Module ℂ G]

/-- Evaluate a tensor against a single Levi test, as a Schwartz function of the twist. -/
def rhoPairing (U : Submodule ℂ (E → ℂ)) (hU : ∀ u : U, Function.HasTemperateGrowth u.val)
    (I : D →ₗ[ℂ] M →ₗ[ℂ] 𝓢(E, ℂ)) (m : M) : U ⊗[ℂ] D →ₗ[ℂ] 𝓢(E, ℂ) :=
  TensorProduct.lift (LinearMap.mk₂ ℂ
    (fun (u : U) (d : D) => SchwartzMap.smulLeftCLM ℂ u.val (I d m))
    (by
      intro u v d
      ext t
      rw [add_apply, SchwartzMap.smulLeftCLM_apply_apply (hU (u + v)),
        SchwartzMap.smulLeftCLM_apply_apply (hU u), SchwartzMap.smulLeftCLM_apply_apply (hU v)]
      exact add_smul _ _ _)
    (by
      intro c u d
      ext t
      rw [smul_apply, SchwartzMap.smulLeftCLM_apply_apply (hU (c • u)),
        SchwartzMap.smulLeftCLM_apply_apply (hU u)]
      exact smul_assoc c (u.val t) (I d m t))
    (by intros; simp)
    (by intros; simp))

variable [MeasurableSpace E] [BorelSpace E]

/-- Fourier coefficients of the tensor pairing, evaluated on constant terms. -/
def rhoHeights (U : Submodule ℂ (E → ℂ)) (hU : ∀ u : U, Function.HasTemperateGrowth u.val)
    (I : D →ₗ[ℂ] M →ₗ[ℂ] 𝓢(E, ℂ)) (R : G →ₗ[ℂ] M) : U ⊗[ℂ] D →ₗ[ℂ] G → E → ℂ where
  toFun v g X := (SchwartzMap.fourierTransformCLM ℂ (rhoPairing U hU I (R g) v)) X
  map_add' a b := by funext g X; simp
  map_smul' c a := by funext g X; simp

/-- Separation by the height integrals (6) and the existence and uniqueness of the linear
coefficient map, given the height formula (1) for a spanning set of distributions. -/
def RhoSpectrumStatement : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {D : Type v} [AddCommGroup D] [Module ℂ D]
    {M : Type w} [AddCommGroup M] [Module ℂ M] {G : Type x} [AddCommGroup G] [Module ℂ G]
    (U : Submodule ℂ (E → ℂ)) (hU : ∀ u : U, Function.HasTemperateGrowth u.val)
    (I : D →ₗ[ℂ] M →ₗ[ℂ] 𝓢(E, ℂ)) (R : G →ₗ[ℂ] M),
    (∀ d, (∀ m, I d m 0 = 0) → d = 0) →
    (∀ t m, ∃ m', ∀ d, I d m' t = I d m 0) →
    (∀ S : Finset D, Dense {t : E | ∀ m, ∃ g, ∀ d ∈ S, I d (R g) t = I d m t}) →
    Function.Injective (rhoHeights U hU I R) ∧
    ∀ (Θ : D →ₗ[ℂ] G → E → ℂ) (A : Set D), Submodule.span ℂ A = ⊤ →
      (∀ d ∈ A, ∃ u : U, ∀ g X, Θ d g X =
        heightCoefficient (fun t => u.val t * I d (R g) t) X) →
      ∃! ρ : D →ₗ[ℂ] U ⊗[ℂ] D, ∀ d g X,
        Θ d g X = heightCoefficient (rhoPairing U hU I (R g) (ρ d)) X

end Langlands.Stabilization.Local.Archimedean
