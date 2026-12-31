import Langlands.Endoscopy.GenericIntertwining.ComplexClassicalTemperedStatements

/-! # Tempered embeddings for split complex even special orthogonal groups -/

set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ComplexClassical

open ClassicalForm Langlands.RealReductive MeasureTheory
open Langlands.LocalFactor.Archimedean (ComplexCharacterData)

universe w

/-- An irreducible unitary tempered representation embeds isometrically and equivariantly
into the normalized principal series of a unitary tuple of characters. -/
def EvenTemperedEmbeddingStatement (m : ℕ) : Prop :=
  ∀ [MeasurableSpace (specialComplex m).zeroGroup] [BorelSpace (specialComplex m).zeroGroup]
    (μ₀ : Measure (specialComplex m).zeroGroup) [Measure.IsHaarMeasure μ₀]
    (π : HilbertRepresentation.{0, w} (evenSO m true ℂ)),
    π.IsIrreducible → π.IsUnitary → IsTempered (specialComplex m) π μ₀ →
      ∃ d : Fin (m + 1) → ComplexCharacterData, IsUnitary (dataCharacter d) ∧
        ∃ e : π.Space →ₗᵢ[ℂ] (evenPrincipalSeries m d).Space,
          ∀ g x, e (π.action g x) = (evenPrincipalSeries m d).action g (e x)

end Langlands.Endoscopy.GenericIntertwining.ComplexClassical
