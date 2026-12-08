import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviRealization

/-! # Independence of the standard intertwining integral from the Levi realization -/

noncomputable section

set_option autoImplicit false

open MeasureTheory

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.GeneralLinear Langlands.HarmonicAnalysis

/-- The absolutely convergent standard intertwining integral agrees with the transported
scalar-model operator in every smooth realization of the admissible block Levi module. -/
def RealizationTransportStatement : Prop :=
  ∀ {F : Type} [RCLike F] [MeasurableSpace F] [BorelSpace F] {N : ℕ} {B : BlockShape N}
    (μ : AdditiveHaarMeasure F) (σ : Equiv.Perm (Fin B.length)) (π : Blocks F B)
    (s : Fin B.length → ℂ)
    (A : InducedMap π s (permutedBlocks σ π) (permutedParameter σ s))
    (ρ : LeviCoefficients π →ₗ[ℂ] (B.Levi F → ℂ)),
    (∀ i, IsAdmissibleGKModule (π i).gkRep) → IsLeviRealization ρ →
    IsIntertwiningIntegral μ σ π s A →
    ∀ f : inducedKFinite π s,
      (∀ g : Langlands.GeneralLinear N F,
        Integrable (fun x : InversionCoordinates B σ → F =>
          transportRealization s ρ f
            ((weylRepresentative F B σ)⁻¹ * inversionRadical F B σ x * g))
          (Measure.pi fun _ => μ.measure)) →
      ∀ g : Langlands.GeneralLinear N F,
        (∫ x, transportRealization s ρ f
          ((weylRepresentative F B σ)⁻¹ * inversionRadical F B σ x * g)
          ∂(Measure.pi fun _ => μ.measure)) =
          transportRealization (permutedParameter σ s) (permutedRealization σ ρ) (A.val f) g

end Langlands.NormalizedIntertwining.Archimedean
