import Langlands.Endoscopy.GenericIntertwining.ComplexClassicalPrincipalSeries
import Langlands.Representation.RealReductive.Tempered

/-! # Tempered representations of the complex classical groups: statements

The tempered dual of `Sp_{2n}(ℂ)`, `SO_{2n+1}(ℂ)` and split `SO_{2m+2}(ℂ)` through the unitary
principal series `I(χ)`: every irreducible unitary tempered representation is some `I(χ)` with
`χ` unitary, every such `I(χ)` is irreducible, and `I(χ) ≅ I(χ')` exactly when `χ'` is a Weyl
conjugate of `χ`. -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ComplexClassical

open SplitBC ClassicalForm Langlands.RealReductive MeasureTheory
open Langlands.LocalFactor.Archimedean (ComplexCharacterData)

universe v w w'

/-- Unitary equivalence: a linear isometric isomorphism of the spaces intertwining the
actions. -/
def IsUnitaryEquivalent {G : Type v} [Group G] [TopologicalSpace G]
    (π : HilbertRepresentation.{v, w} G) (π' : HilbertRepresentation.{v, w'} G) : Prop :=
  ∃ e : π.Space ≃ₗᵢ[ℂ] π'.Space, ∀ (g : G) (x : π.Space), e (π.action g x) = π'.action g (e x)

/-! ### `Sp_{2n}(ℂ)` and `SO_{2n+1}(ℂ)` -/

/-- **Tempered presentation**: every irreducible unitary tempered representation of
`Sp_{2n}(ℂ)` or `SO_{2n+1}(ℂ)` is unitarily equivalent to a principal series `I(χ)` with `χ`
unitary. -/
def BCTemperedPresentationStatement (b : Family) (n : ℕ) : Prop :=
  ∀ [MeasurableSpace (bcComplex b n).zeroGroup] [BorelSpace (bcComplex b n).zeroGroup]
    (μ₀ : Measure (bcComplex b n).zeroGroup) [Measure.IsHaarMeasure μ₀]
    (π : HilbertRepresentation.{0, w} (points b n ℂ)),
    π.IsIrreducible → π.IsUnitary → IsTempered (bcComplex b n) π μ₀ →
      ∃ d : Fin n → ComplexCharacterData, IsUnitary (dataCharacter d) ∧
        IsUnitaryEquivalent π (bcPrincipalSeries b d)

/-- **Irreducibility**: for unitary `χ`, singular or not, `I(χ)` is irreducible. -/
def BCPrincipalSeriesIrreducibleStatement (b : Family) (n : ℕ) : Prop :=
  ∀ d : Fin n → ComplexCharacterData, IsUnitary (dataCharacter d) →
    (bcPrincipalSeries b d).IsIrreducible

/-- **Disjointness**: equivalent unitary principal series have Weyl-conjugate characters. -/
def BCPrincipalSeriesDisjointStatement (b : Family) (n : ℕ) : Prop :=
  ∀ d d' : Fin n → ComplexCharacterData, IsUnitary (dataCharacter d) →
    IsUnitary (dataCharacter d') → (bcPrincipalSeries b d).IsEquivalent (bcPrincipalSeries b d') →
      WeylRelated (dataCharacter d) (dataCharacter d')

/-- **Weyl invariance**: Weyl-conjugate unitary characters give unitarily equivalent principal
series. -/
def BCPrincipalSeriesWeylStatement (b : Family) (n : ℕ) : Prop :=
  ∀ d d' : Fin n → ComplexCharacterData, IsUnitary (dataCharacter d) →
    WeylRelated (dataCharacter d) (dataCharacter d') →
      IsUnitaryEquivalent (bcPrincipalSeries b d) (bcPrincipalSeries b d')

/-! ### Split `SO_{2m+2}(ℂ)` -/

/-- **Tempered presentation** for split `SO_{2m+2}(ℂ)`. -/
def EvenTemperedPresentationStatement (m : ℕ) : Prop :=
  ∀ [MeasurableSpace (specialComplex m).zeroGroup] [BorelSpace (specialComplex m).zeroGroup]
    (μ₀ : Measure (specialComplex m).zeroGroup) [Measure.IsHaarMeasure μ₀]
    (π : HilbertRepresentation.{0, w} (evenSO m true ℂ)),
    π.IsIrreducible → π.IsUnitary → IsTempered (specialComplex m) π μ₀ →
      ∃ d : Fin (m + 1) → ComplexCharacterData, IsUnitary (dataCharacter d) ∧
        IsUnitaryEquivalent π (evenPrincipalSeries m d)

/-- **Irreducibility** for split `SO_{2m+2}(ℂ)`. -/
def EvenPrincipalSeriesIrreducibleStatement (m : ℕ) : Prop :=
  ∀ d : Fin (m + 1) → ComplexCharacterData, IsUnitary (dataCharacter d) →
    (evenPrincipalSeries m d).IsIrreducible

/-- **Disjointness** for split `SO_{2m+2}(ℂ)`: equivalent unitary principal series have
characters related by a signed permutation with an even number of inversions. -/
def EvenPrincipalSeriesDisjointStatement (m : ℕ) : Prop :=
  ∀ d d' : Fin (m + 1) → ComplexCharacterData, IsUnitary (dataCharacter d) →
    IsUnitary (dataCharacter d') →
      (evenPrincipalSeries m d).IsEquivalent (evenPrincipalSeries m d') →
        EvenWeylRelated (dataCharacter d) (dataCharacter d')

/-- **Weyl invariance** for split `SO_{2m+2}(ℂ)`. -/
def EvenPrincipalSeriesWeylStatement (m : ℕ) : Prop :=
  ∀ d d' : Fin (m + 1) → ComplexCharacterData, IsUnitary (dataCharacter d) →
    EvenWeylRelated (dataCharacter d) (dataCharacter d') →
      IsUnitaryEquivalent (evenPrincipalSeries m d) (evenPrincipalSeries m d')

end Langlands.Endoscopy.GenericIntertwining.ComplexClassical
