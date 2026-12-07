import Langlands.Representation.NormalizedIntertwining.Archimedean.SingletonStrictCone
import Langlands.Representation.NormalizedIntertwining.Archimedean.CompositionGeometry

/-!
# The intertwining integral of a length-additive product

If the lengths of `σ` and `τ` add, the intertwining integral for `τσ` is the composite of the
integrals for `σ` and for `τ`, provided the integral for `τσ` converges absolutely.
-/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator TensorProduct
open MeasureTheory

set_option backward.isDefEq.respectTransparency false

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.HarmonicAnalysis

variable {F : Type} [RCLike F]
variable {N : ℕ} (B : BlockShape N)

/-- A `K`-finite function of a block induction is continuous. -/
theorem continuous_of_mem_inducedKFinite {π : Blocks F B} {s : Fin B.length → ℂ}
    (f : inducedKFinite π s) : Continuous (f : Langlands.GeneralLinear N F → ℂ) :=
  f.2.1.1.continuous

/-- For a length-additive product `τσ`, the point `w_{τσ}⁻¹ n_{τσ}(c X) g` of the composite
integral is `w_σ⁻¹ n_σ(X₁) (w_τ⁻¹ n_τ(X₂) g)`. -/
theorem weylRepresentative_inv_mul_inversionRadical_of_length_additive
    {σ τ : Equiv.Perm (Fin B.length)}
    (h : permutationInversionCount B.length (τ * σ) =
      permutationInversionCount B.length τ + permutationInversionCount B.length σ)
    (x : InversionCoordinates B σ → F) (y : InversionCoordinates (permutedShape B σ) τ → F)
    (z : InversionCoordinates B (τ * σ) → F)
    (hz : inversionRadical F B (τ * σ) z =
      weylRepresentative F (permutedShape B σ) τ * inversionRadical F B σ x *
        (weylRepresentative F (permutedShape B σ) τ)⁻¹ *
        inversionRadical F (permutedShape B σ) τ y)
    (g : Langlands.GeneralLinear N F) :
    (weylRepresentative F B (τ * σ))⁻¹ * inversionRadical F B (τ * σ) z * g =
      (weylRepresentative F B σ)⁻¹ * inversionRadical F B σ x *
        ((weylRepresentative F (permutedShape B σ) τ)⁻¹ *
          inversionRadical F (permutedShape B σ) τ y * g) := by
  rw [hz, weylRepresentative_mul_of_length_additive F B h]
  group

variable [MeasurableSpace F] [BorelSpace F]

/-- **Composition of intertwining integrals.** Let the lengths of `σ` and `τ` add. If `A₂` is
the intertwining integral for `σ` at `s` and `A₁` that for `τ` at `σ s` on `I(σπ, σ s)`, and the
integral for `τσ` converges absolutely for every `K`-finite `f` and every `g`, then the
composite `A₁ ∘ A₂` is the intertwining integral for `τσ` at `s`. -/
theorem isIntertwiningIntegral_comp (μ : AdditiveHaarMeasure F)
    {σ τ : Equiv.Perm (Fin B.length)}
    (h : permutationInversionCount B.length (τ * σ) =
      permutationInversionCount B.length τ + permutationInversionCount B.length σ)
    (π : Blocks F B) (s : Fin B.length → ℂ)
    (A₂ : InducedMap π s (permutedBlocks σ π) (permutedParameter σ s))
    (A₁ : InducedMap (permutedBlocks σ π) (permutedParameter σ s)
      (permutedBlocks (B := permutedShape B σ) τ (permutedBlocks σ π))
      (permutedParameter (B := permutedShape B σ) τ (permutedParameter σ s)))
    (h₂ : IsIntertwiningIntegral μ σ π s A₂)
    (h₁ : IsIntertwiningIntegral (B := permutedShape B σ) μ τ (permutedBlocks σ π)
      (permutedParameter σ s) A₁)
    (hint : ∀ (f : inducedKFinite π s) (g : Langlands.GeneralLinear N F),
      Integrable (fun x : InversionCoordinates B (τ * σ) → F =>
        (f : Langlands.GeneralLinear N F → ℂ)
          ((weylRepresentative F B (τ * σ))⁻¹ * inversionRadical F B (τ * σ) x * g))
        (Measure.pi fun _ => μ.measure)) :
    IsIntertwiningIntegral μ (τ * σ) π s
      (HarishChandraPair.coefficientIntertwinersComp A₂ A₁) :=
  IsIntertwiningIntegral.compPermuted h h₂ h₁ hint

end Langlands.NormalizedIntertwining.Archimedean
