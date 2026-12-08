import Langlands.Representation.RealReductive.NormalizedInverseCoefficient
import Langlands.Representation.RealReductive.OrbitalIntegral
import Langlands.Representation.RealReductive.RegularCharacter

/-!
# Regular orbital density for discrete-series coefficients

This statement applies tempered character separation to the sum of a restricted compact test
and a multiple of a normalized inverse coefficient, in a fixed compact central character.
-/

set_option autoImplicit false

namespace Langlands.RealReductive

open MeasureTheory
open scoped Langlands.RealReductive

universe u v w w'

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Let `f = φ + c b` on `⁰G`, where `φ` is a test with split character `χ` and compact
central character `κ`, and `b` is the normalized inverse coefficient of a discrete series
with inverse characters. If `f` pairs to zero with every regular character of an
irreducible tempered representation with the same inverse characters, its regular
orbital integrals vanish. -/
def DiscreteSeriesCoefficientOrbitalDensityStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  R.IsConnectedRealPoints →
  ∀ (μ : Measure R.zeroGroup), μ.IsHaarMeasure →
  ∀ (χ : R.splitComponent →* ℂˣ), Continuous χ →
  ∀ (Z : Subgroup R.zeroGroup), IsCompact (Z : Set R.zeroGroup) →
    Z ≤ (Subgroup.center G).comap R.zeroGroup.subtype →
  ∀ (κ : Z →* ℂˣ), Continuous κ →
  ∀ (π : HilbertRepresentation.{v, w} G) (x : π.Space) (d : ℝ),
    π.IsIrreducible → IsDiscreteSeries R π μ →
    (∀ (a : R.splitComponent) (y : π.Space), π.action (a : G) y = (χ a : ℂ)⁻¹ • y) →
    (∀ (z : Z) (y : π.Space), π.action ((z : R.zeroGroup) : G) y = (κ z : ℂ)⁻¹ • y) →
    R.IsNormalizedInverseCoefficient π μ x d →
  ∀ (φ : G → ℂ), φ ∈ TestFunction R χ →
    (∀ (z : Z) (g : R.zeroGroup), φ ((z : R.zeroGroup) * g) = (κ z : ℂ) * φ (g : G)) →
  ∀ (c : ℂ),
    let f : R.zeroGroup → ℂ := fun g => φ (g : G) + c * R.normalizedInverseCoefficient π x d g
    (∀ (τ : HilbertRepresentation.{v, w'} G) (Θ : R.zeroGroup → ℂ),
      τ.IsIrreducible → IsTempered R τ μ →
      (∀ (a : R.splitComponent) (y : τ.Space), τ.action (a : G) y = (χ a : ℂ)⁻¹ • y) →
      (∀ (z : Z) (y : τ.Space), τ.action ((z : R.zeroGroup) : G) y = (κ z : ℂ)⁻¹ • y) →
      IsRegularCharacterFunction (R := R) τ χ μ Θ → (∫ g, f g * Θ g ∂μ) = 0) →
    ∀ (γ : R.zeroGroup), R.IsRegular (γ : G) →
      ∀ measures : OrbitalMeasureData (R := R) μ γ, orbitalIntegralOn measures f = 0

end Langlands.RealReductive
