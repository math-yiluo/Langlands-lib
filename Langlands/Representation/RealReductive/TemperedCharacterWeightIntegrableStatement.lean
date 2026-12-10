import Langlands.Representation.RealReductive.RegularCharacter
import Langlands.Representation.RealReductive.SphericalFunction
import Langlands.Representation.RealReductive.Tempered

noncomputable section

open MeasureTheory

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G) [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]

/-- **Tempered characters against the weight `Ξ (1 + σ)^{-r}`** (derived: the sources,
Wallach 1988, 8.6.1 and 8.6.3, pp. 320–322, and Harish-Chandra 1966, Theorem 7 and its
Corollary, pp. 38–39, Lemma 25, pp. 35–36, and Theorem 5, p. 32, give the character bound
and the orbital estimates in their settings; the Markdown sketches the transfer to this
scope): a
regular character function `Θ` of an irreducible tempered representation `τ`, whose split
component acts by a character, satisfies `∫ |Θ| Ξ (1 + σ)^{-r} dμ < ∞` on `⁰G` for some
`r ≥ 0`. -/
def TemperedCharacterWeightIntegrableStatement : Prop :=
  R.IsInnerType →
  ∀ (dI : R.IwasawaCoordinates) (μ : Measure R.zeroGroup), μ.IsHaarMeasure →
  ∀ (τ : HilbertRepresentation.{v, w} G) (χ : R.splitComponent →* ℂˣ) (Θ : R.zeroGroup → ℂ),
    τ.IsIrreducible → IsTempered R τ μ →
    (∀ (a : R.splitComponent) (y : τ.Space), τ.action (a : G) y = (↑((χ a)⁻¹) : ℂ) • y) →
    IsRegularCharacterFunction τ χ μ Θ →
    ∃ r : ℝ, 0 ≤ r ∧
      Integrable (fun g : R.zeroGroup => Θ g * (RealReductiveGroup.sphericalXi dI (g : G) *
        (1 + R.cartanLength (g : G)) ^ (-r) : ℝ)) μ

end Langlands.RealReductive
