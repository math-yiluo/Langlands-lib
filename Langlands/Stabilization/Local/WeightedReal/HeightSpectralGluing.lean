import Langlands.Stabilization.Local.WeightedReal.AlmostCompact
import Langlands.Stabilization.Local.WeightedReal.HeightFourier
import Mathlib.Analysis.Distribution.FourierMultiplier

/-! # Compatibility of projected spectral cutoffs in MW V.1.2 -/

noncomputable section

open Langlands.Analysis
open scoped ContDiff Manifold RealInnerProductSpace SchwartzMap

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

variable {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
  [FiniteDimensional ℝ A] [MeasurableSpace A] [BorelSpace A]
  {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
  [FiniteDimensional ℝ B] [MeasurableSpace B] [BorelSpace B]

/-- Multiply the height coefficient by the pullback of a compact cutoff. -/
def heightSpectralAction (p : A →L[ℝ] B) (b : ManifoldTestFunction 𝓘(ℝ, B) B) :
    𝓢(A, ℂ) →L[ℂ] 𝓢(A, ℂ) :=
  SchwartzMap.fourierMultiplierCLM ℂ (b.val ∘ p)

/-- Symmetry of the double cutoff at every unitary parameter. -/
def compatibleSpectra (i : B →L[ℝ] A) (Φ : ManifoldTestFunction 𝓘(ℝ, B) B → 𝓢(A, ℂ)) :
    Prop :=
  ∀ b c, spectralCutoff i (Φ b) c.val = spectralCutoff i (Φ c) b.val

/-- Projected version of the spectral compatibility and gluing in
MW V.1.2 (4). No growth at infinity is required of the glued profile. -/
def HeightSpectralGluingStatement
    (A : Type*) [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [FiniteDimensional ℝ A] [MeasurableSpace A] [BorelSpace A]
    (B : Type*) [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    [FiniteDimensional ℝ B] [MeasurableSpace B] [BorelSpace B] : Prop :=
  ∀ (p : A →L[ℝ] B) (i : B →L[ℝ] A), (∀ X t, ⟪i t, X⟫ = ⟪t, p X⟫) →
    (∀ (b : ManifoldTestFunction 𝓘(ℝ, B) B) (J : 𝓢(A, ℂ)),
      ⇑(heightSpectralAction p b J) = spectralCutoff i J b.val ∧
      ∀ X, heightCoefficient (heightSpectralAction p b J) X =
        b.val (p X) * heightCoefficient J X) ∧
    IsClosed {Φ | compatibleSpectra i Φ} ∧
    ∀ Φ : ManifoldTestFunction 𝓘(ℝ, B) B → 𝓢(A, ℂ),
      compatibleSpectra i Φ ↔
      ∃! F : A → ℂ, ContDiff ℝ ∞ F ∧
        ∀ b X, heightCoefficient (Φ b) X = b.val (p X) * F X

#check HeightSpectralGluingStatement

end Langlands.Stabilization.Local.WeightedReal
