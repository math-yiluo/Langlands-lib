import Langlands.Stabilization.Local.WeightedReal.HeightFourier
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-! # Induced spectral blocks and the finite type property of rational theta

MW IX.5.7 (7)–(8). Each block fixes the inducing Levi, infinitesimal parameter and relative
twist. A support bound involves only the first two, grouped into ambient spectral types.
-/

noncomputable section

open Langlands.Stabilization.Local.WeightedReal Classical
open scoped FourierTransform SchwartzMap TensorProduct

namespace Langlands.Stabilization.Local.Archimedean

universe u v w x y z r s

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {D : Type v} [AddCommGroup D] [Module ℂ D] {M : Type w}
  {ι : Type z} {Λ : ι → Type r}

/-- Support on the spectral types in `S`, tested at all relative and central twists. -/
def OnSpectralTypes (B : ∀ i, Λ i → Submodule ℂ D) (I : D → M → 𝓢(E, ℂ))
    (S : Finset ι) (m : M) : Prop :=
  ∀ i, i ∉ S → ∀ l, ∀ d ∈ B i l, ∀ t, I d m t = 0

/-- Preservation of the induced blocks by the tensor coefficient and preservation of
finite compact types by rational theta. We assume a spanning description for each block,
the generator formula on constituents with the same multiplier, the Fourier and cutoff
identities, and the spectral criteria for finite types. -/
def RhoBlocksStatement : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {D : Type v} [AddCommGroup D] [Module ℂ D]
    {M : Type w} {G : Type x} {A : Type y} {ι : Type z} {Λ : ι → Type r}
    (B : ∀ i, Λ i → Submodule ℂ D) (U : Submodule ℂ (E → ℂ))
    (ρ : D →ₗ[ℂ] U ⊗[ℂ] D) (F : U ⊗[ℂ] D →ₗ[ℂ] G → E → ℂ), Function.Injective F →
    (∀ i l, ∃ Y : Set D, Submodule.span ℂ Y = B i l ∧
      ∀ d ∈ Y, ∃ u : U, d ∈ Submodule.span ℂ {p | F (ρ p) = F (u ⊗ₜ[ℂ] p)}) →
    (∀ i l, B i l ≤ (LinearMap.range ((B i l).subtype.lTensor (↥U))).comap ρ) ∧
    ∀ (R : G → M) (Θ : G → A) (I : D → M → 𝓢(E, ℂ))
      {C : Type s} (val : C → E → ℂ) (cut : C → A → M),
      (∀ u : U, ∀ d g X, F (u ⊗ₜ[ℂ] d) g X =
        heightCoefficient (fun t => u.val t * I d (R g) t) X) →
      (∀ b g d X, heightCoefficient (I d (cut b (Θ g))) X = val b X * F (ρ d) g X) →
      (∀ g S, OnSpectralTypes B I S (R g) → ∀ b, OnSpectralTypes B I S (cut b (Θ g))) ∧
      ∀ (finG : Set G) (finA : Set A),
        (∀ g ∈ finG, ∃ S, OnSpectralTypes B I S (R g)) →
        (∀ a, (∃ S, ∀ b, OnSpectralTypes B I S (cut b a)) → a ∈ finA) →
        Set.MapsTo Θ finG finA

end Langlands.Stabilization.Local.Archimedean
