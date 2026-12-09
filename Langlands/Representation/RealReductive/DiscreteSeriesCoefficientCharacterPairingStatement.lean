import Langlands.Representation.RealReductive.NormalizedInverseCoefficient
import Langlands.Representation.RealReductive.RegularCharacter

noncomputable section

open MeasureTheory
open Langlands.Archimedean (linearRepresentation)

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w w'

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G) [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]

/-- The normalized inverse coefficient of a discrete series is integrable against a regular
character of an irreducible tempered representation with the same split character. The
pairing is zero when the tempered representation lies outside the discrete series. -/
def DiscreteSeriesCoefficientCharacterPairingStatement : Prop :=
  R.IsInnerType →
  ∀ (μ : Measure R.zeroGroup), μ.IsHaarMeasure →
  ∀ (π : HilbertRepresentation.{v, w} G) (χ : R.splitComponent →* ℂˣ)
    (ω : Subgroup.center G →* ℂˣ),
    π.IsIrreducible → IsDiscreteSeries R π μ →
    (∀ (a : R.splitComponent) (x : π.Space), π.action (a : G) x = (↑((χ a)⁻¹) : ℂ) • x) →
    HasCentralCharacter R (linearRepresentation π.action) ω →
    ∀ (x : π.Space) (d : ℝ), R.IsNormalizedInverseCoefficient π μ x d →
    let b := R.normalizedInverseCoefficient π x d
    ∀ (τ : HilbertRepresentation.{v, w'} G) (Θ : R.zeroGroup → ℂ),
      τ.IsIrreducible → IsTempered R τ μ →
      (∀ (a : R.splitComponent) (y : τ.Space), τ.action (a : G) y = (↑((χ a)⁻¹) : ℂ) • y) →
      IsRegularCharacterFunction τ χ μ Θ →
      Integrable (fun g : R.zeroGroup => b g * Θ g) μ ∧
        (¬ IsDiscreteSeries R τ μ → (∫ g, b g * Θ g ∂μ) = 0)

end Langlands.RealReductive
