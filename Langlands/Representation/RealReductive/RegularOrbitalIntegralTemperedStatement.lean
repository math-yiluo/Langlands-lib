import Langlands.Representation.RealReductive.OrbitalIntegral
import Langlands.Representation.RealReductive.Regular
import Langlands.Representation.RealReductive.Schwartz

noncomputable section

open MeasureTheory
open Langlands.TraceFormula (twistedOrbitFunction)
open scoped ENNReal NNReal

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

/-- **Regular orbital integrals are tempered on nonnegative test functions** (derived: the
sources, Wallach 1988, Theorems 7.4.6 and 7.4.10, pp. 247 and 250, and Harish-Chandra 1966,
Lemma 26, p. 35, bound the invariant integral `F_f^H` on a Cartan subgroup by a continuous
seminorm of the Schwartz space, for groups of their classes; the Markdown sketches the
transfer to this scope): at a regular element `γ` of `⁰G` there are finitely many triples
`(left i, right i, s i)` of words in the Lie algebra of `⁰G` and real exponents such that,
for every choice of orbital measures, some constant `C` bounds the lower integral of
`ẋ ↦ f(x⁻¹ γ x)` over the coset space `Z₀(γ)\⁰G` by `C` times the sum of the weighted
derivative seminorms `sup |D_i f| Ξ⁻¹ (1 + σ)^{s i}`, for every nonnegative compactly
supported function `f` of the Harish-Chandra Schwartz space of `⁰G`. Here `Ξ` is the
spherical function of a choice of Iwasawa coordinates, `σ` the Cartan length and `D_i` the
mixed invariant derivative of the words `left i` and `right i`. -/
def RegularOrbitalIntegralTemperedStatement : Prop :=
  R.IsInnerType →
  ∀ (dI : R.IwasawaCoordinates) (μ : Measure R.zeroGroup), μ.IsHaarMeasure →
  ∀ γ : R.zeroGroup, R.IsRegular (γ : G) →
  ∃ (n : ℕ) (left right : Fin n → List R.zeroGroupLieAlgebra) (s : Fin n → ℝ),
    ∀ measures : OrbitalMeasureData μ γ, ∃ C : ℝ≥0,
      ∀ f : R.zeroGroup → ℝ, (∀ g, 0 ≤ f g) → HasCompactSupport f →
        RealReductiveGroup.schwartzSpace dI (fun g => (f g : ℂ)) →
        ∫⁻ x, ‖twistedOrbitFunction (MonoidHom.id R.zeroGroup) γ f x‖ₑ ∂measures.quotient ≤
          (C : ℝ≥0∞) * ∑ i, RealReductiveGroup.schwartzDerivativeSeminorm dI (left i) (right i)
            (s i) (fun g => (f g : ℂ))

end Langlands.RealReductive
