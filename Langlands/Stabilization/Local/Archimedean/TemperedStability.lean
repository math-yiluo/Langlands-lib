import Langlands.Stabilization.Local.Archimedean.RhoSpectrum
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-! # Stable tensor image from vanishing on unstable tests (MW IX.7.3) -/

noncomputable section

open Langlands.Stabilization.Local.WeightedReal
open scoped SchwartzMap TensorProduct

namespace Langlands.Stabilization.Local.Archimedean

universe e d m g

/-- Simultaneous interpolation on the imaginary axis by inputs in `K`, the
kernel of stable projection. Only functionals killing `D₀` are prescribed. -/
def UnstableInterpolation {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D : Type d} [AddCommGroup D] [Module ℂ D] (D₀ : Submodule ℂ D)
    {M : Type m} [AddCommGroup M] [Module ℂ M] {G : Type g} [AddCommGroup G] [Module ℂ G]
    (K : Submodule ℂ G) (I : D →ₗ[ℂ] M →ₗ[ℂ] 𝓢(E, ℂ)) (R : G →ₗ[ℂ] M) : Prop :=
  ∀ S : Finset D, Dense {t : E | ∀ l : Module.Dual ℂ D, D₀ ≤ LinearMap.ker l →
    ∃ f ∈ K, ∀ d ∈ S, I d (R f) t = l d}

/-- The height formula detects the stable subspace of multiplier tensors. In
particular the last step from IX.6.1 and IX.6.3 to IX.6.4 needs only dense
imaginary interpolation once the height evaluations vanish on unstable tests. -/
def TemperedStabilityStatement : Prop :=
  ∀ {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {D : Type d} [AddCommGroup D] [Module ℂ D]
    (D₀ : Submodule ℂ D) (U : Submodule ℂ (E → ℂ))
    (hU : ∀ u : U, Function.HasTemperateGrowth u.val)
    {M : Type m} [AddCommGroup M] [Module ℂ M] {G : Type g} [AddCommGroup G] [Module ℂ G]
    (K : Submodule ℂ G) (I : D →ₗ[ℂ] M →ₗ[ℂ] 𝓢(E, ℂ)) (R : G →ₗ[ℂ] M),
    (∀ d ∈ D₀, ∀ f ∈ K, I d (R f) = 0) →
    UnstableInterpolation D₀ K I R →
    ∀ σ : U ⊗[ℂ] D, σ ∈ LinearMap.range (D₀.subtype.lTensor (↥U)) ↔
      ∀ f ∈ K, ∀ X, heightCoefficient (rhoPairing U hU I (R f) σ) X = 0

end Langlands.Stabilization.Local.Archimedean
