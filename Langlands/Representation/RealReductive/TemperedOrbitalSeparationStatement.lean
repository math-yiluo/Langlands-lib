import Langlands.Representation.RealReductive.OrbitalIntegral
import Langlands.Representation.RealReductive.RegularCharacter
import Langlands.Representation.RealReductive.Schwartz
import Langlands.Representation.RealReductive.Tempered

/-!
# Separation of regular orbital integrals by tempered characters

The statement concerns the Harish-Chandra Schwartz space on `⁰G = R.zeroGroup` for the
real points of a connected linear reductive group.
-/

set_option autoImplicit false

namespace Langlands.RealReductive

open MeasureTheory
open scoped Langlands.RealReductive

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- For a Schwartz function on `⁰G`, if every regular character of an irreducible
tempered representation with split character `χ⁻¹` has an integrable, zero pairing
with the function, all its regular orbital integrals vanish. See Arthur (1978),
Theorem 2 and its Corollary (a), p. 388. -/
def TemperedOrbitalSeparationStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  R.IsConnectedRealPoints →
  ∀ (coordinates : R.IwasawaCoordinates) (μ : Measure R.zeroGroup), μ.IsHaarMeasure →
  ∀ (χ : R.splitComponent →* ℂˣ), Continuous χ →
  ∀ (f : R.zeroGroup → ℂ), RealReductiveGroup.schwartzSpace coordinates f →
    (∀ (τ : HilbertRepresentation.{v, w} G) (Θ : R.zeroGroup → ℂ),
      τ.IsIrreducible → IsTempered R τ μ →
      (∀ (a : R.splitComponent) (x : τ.Space), τ.action (a : G) x = (χ a : ℂ)⁻¹ • x) →
      IsRegularCharacterFunction (R := R) τ χ μ Θ →
      Integrable (fun g => f g * Θ g) μ ∧ (∫ g, f g * Θ g ∂μ) = 0) →
    ∀ (γ : R.zeroGroup), R.IsRegular (γ : G) →
      ∀ measures : OrbitalMeasureData (R := R) μ γ, orbitalIntegralOn measures f = 0

end Langlands.RealReductive
