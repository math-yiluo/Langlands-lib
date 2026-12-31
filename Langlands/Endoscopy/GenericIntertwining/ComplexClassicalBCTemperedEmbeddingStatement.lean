import Langlands.Endoscopy.GenericIntertwining.ComplexClassicalTemperedStatements

/-! # Tempered embedding in a unitary principal series of types B and C -/

set_option autoImplicit false
namespace Langlands.Endoscopy.GenericIntertwining.ComplexClassical

open SplitBC ClassicalForm Langlands.RealReductive _root_.MeasureTheory
open Langlands.LocalFactor.Archimedean (ComplexCharacterData)

universe w

/-- The embedding assertion, with no irreducibility requirement on the principal series. -/
def BCTemperedEmbeddingStatement (b : Family) (n : ℕ) : Prop :=
  ∀ [MeasurableSpace (bcComplex b n).zeroGroup] [BorelSpace (bcComplex b n).zeroGroup]
    (μ : Measure (bcComplex b n).zeroGroup) [μ.IsHaarMeasure]
    (π : HilbertRepresentation.{0,w} (points b n ℂ)),
    π.IsIrreducible → π.IsUnitary → IsTempered (bcComplex b n) π μ →
      ∃ d : Fin n → ComplexCharacterData, IsUnitary (dataCharacter d) ∧
        ∃ e : π.Space →ₗᵢ[ℂ] (bcPrincipalSeries b d).Space,
          ∀ g x, e (π.action g x) = (bcPrincipalSeries b d).action g (e x)

end Langlands.Endoscopy.GenericIntertwining.ComplexClassical
