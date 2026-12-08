import Langlands.Representation.NormalizedIntertwining.Archimedean.TransferCombinatorics
import Langlands.Representation.NormalizedIntertwining.RefinementWeyl

/-!
# Inversion integrals under block refinement

The coarse block permutation and the permutation that moves its refined blocks together
have the same matrix inversion roots. Reindexing through these roots preserves the product
measure and identifies the archimedean intertwining integral arguments.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Geometric MeasureTheory

variable {N : ℕ} (B : BlockShape N) (C : BlockRefinement B)
  (σ : Equiv.Perm (Fin B.length))

/-- Identify the refined inversion coordinates with the coarse ones by their matrix entries. -/
def refinementInversionCoordinatesEquiv :
    InversionCoordinates (B.flatten C) (refinedPermutation B C σ) ≃ InversionCoordinates B σ :=
  (Unnormalized.inversionCoordinatesEquiv (B.flatten C) (refinedPermutation B C σ)).trans
    ((Equiv.cast (congrArg InversionRoot (refined_blockPermutation B C σ))).trans
      (Unnormalized.inversionCoordinatesEquiv B σ).symm)

/-- The signed Weyl representative agrees with that of the refined permutation. -/
theorem weylRepresentative_refinedPermutation (F : Type) [RCLike F] :
    weylRepresentative F (B.flatten C) (refinedPermutation B C σ) =
      weylRepresentative F B σ :=
  congrArg (titsLift F) (refined_blockPermutation B C σ)

variable {F : Type} [RCLike F] [MeasurableSpace F] (μ : Measure F) [SigmaFinite μ]
  {E : Type*} [NormedAddCommGroup E]

omit [RCLike F] in
/-- The coordinate equivalence preserves the product of the same measures on each entry. -/
theorem measurePreserving_refinementInversionCoordinatesEquiv :
    MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ => F) (refinementInversionCoordinatesEquiv B C σ))
      (Measure.pi fun _ => μ) (Measure.pi fun _ => μ) :=
  measurePreserving_piCongrLeft (fun _ : InversionCoordinates B σ => μ)
    (refinementInversionCoordinatesEquiv B C σ)

/-- The two intertwining integrands have the same integrability after refinement. -/
theorem integrable_inversionRadical_refinedPermutation_iff
    (φ : Langlands.GeneralLinear N F → E) :
    Integrable (fun x => φ (inversionRadical F (B.flatten C) (refinedPermutation B C σ) x))
        (Measure.pi fun _ => μ) ↔
      Integrable (fun x => φ (inversionRadical F B σ x)) (Measure.pi fun _ => μ) := by
  rw [integrable_inversionRadical_iff, integrable_inversionRadical_iff,
    refined_blockPermutation]

/-- Refining the blocks preserves integration over the inversion radical. -/
theorem integral_inversionRadical_refinedPermutation [NormedSpace ℝ E]
    (φ : Langlands.GeneralLinear N F → E) :
    ∫ x, φ (inversionRadical F (B.flatten C) (refinedPermutation B C σ) x)
        ∂(Measure.pi fun _ => μ) =
      ∫ x, φ (inversionRadical F B σ x) ∂(Measure.pi fun _ => μ) := by
  rw [integral_inversionRadical, integral_inversionRadical, refined_blockPermutation]

/-- Refinement preserves absolute convergence and the value of the full integral. -/
theorem intertwiningIntegral_refinedPermutation [NormedSpace ℝ E]
    (φ : Langlands.GeneralLinear N F → E) (g : Langlands.GeneralLinear N F) :
    let coarse := fun x => φ ((weylRepresentative F B σ)⁻¹ * inversionRadical F B σ x * g)
    let fine := fun x => φ ((weylRepresentative F (B.flatten C) (refinedPermutation B C σ))⁻¹ *
      inversionRadical F (B.flatten C) (refinedPermutation B C σ) x * g)
    (Integrable fine (Measure.pi fun _ => μ) ↔ Integrable coarse (Measure.pi fun _ => μ)) ∧
      (∫ x, fine x ∂(Measure.pi fun _ => μ)) = ∫ x, coarse x ∂(Measure.pi fun _ => μ) := by
  dsimp only
  rw [weylRepresentative_refinedPermutation]
  exact ⟨integrable_inversionRadical_refinedPermutation_iff B C σ μ
      (fun h => φ ((weylRepresentative F B σ)⁻¹ * h * g)),
    integral_inversionRadical_refinedPermutation B C σ μ
      (fun h => φ ((weylRepresentative F B σ)⁻¹ * h * g))⟩

end Langlands.NormalizedIntertwining.Archimedean
