import Langlands.Representation.RealReductive.OrbitalIntegral
import Langlands.Representation.RealReductive.Regular
import Langlands.Representation.RealReductive.SphericalFunction

noncomputable section

open MeasureTheory
open Langlands.TraceFormula (twistedOrbitFunction)

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

/-- **Convergence of the orbital integrals of the weight `Ξ (1 + σ)^{-r}`** (derived: the
sources, Harish-Chandra 1975, §17, p. 145, and 1966, Theorems 5–6, p. 32, treat Schwartz
integrands, or connected groups with reductive Lie algebra that are acceptable (1966, §7,
p. 15, and §17, p. 32); the Markdown sketches the transfer to this scope): at a regular
element `γ` of `⁰G`
there is `r ≥ 0` such that, for every choice of orbital measures, the orbit function
`ẋ ↦ Ξ(x⁻¹ γ x) (1 + σ(x⁻¹ γ x))^{-r}` is integrable on the coset space `Z₀(γ)\⁰G`. Here `Ξ`
is the spherical function of a choice of Iwasawa coordinates and `σ` the Cartan length. -/
def RegularOrbitalWeightIntegrableStatement : Prop :=
  R.IsInnerType →
  ∀ (dI : R.IwasawaCoordinates) (μ : Measure R.zeroGroup), μ.IsHaarMeasure →
  ∀ γ : R.zeroGroup, R.IsRegular (γ : G) →
  ∃ r : ℝ, 0 ≤ r ∧ ∀ measures : OrbitalMeasureData μ γ,
    Integrable (twistedOrbitFunction (MonoidHom.id R.zeroGroup) γ
      (fun g : R.zeroGroup => RealReductiveGroup.sphericalXi dI (g : G) *
        (1 + R.cartanLength (g : G)) ^ (-r))) measures.quotient

end Langlands.RealReductive
