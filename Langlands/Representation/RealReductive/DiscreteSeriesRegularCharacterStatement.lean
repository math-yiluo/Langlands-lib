import Langlands.Representation.RealReductive.RegularCharacter
import Langlands.Representation.RealReductive.Tempered

noncomputable section

open MeasureTheory
open Langlands.Archimedean (linearRepresentation)

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G) [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]

/-- A discrete series of a group of inner type, with split character `χ⁻¹` and central
character `ω`, has a regular character function on `⁰G` that transforms by `ω` under the
part of the centre lying in `⁰G`. -/
def DiscreteSeriesRegularCharacterStatement : Prop :=
  R.IsInnerType →
  ∀ (μ : Measure R.zeroGroup), μ.IsHaarMeasure →
  ∀ (π : HilbertRepresentation.{v, w} G) (χ : R.splitComponent →* ℂˣ)
    (ω : Subgroup.center G →* ℂˣ),
    π.IsIrreducible → IsDiscreteSeries R π μ →
    (∀ (a : R.splitComponent) (x : π.Space), π.action (a : G) x = (↑((χ a)⁻¹) : ℂ) • x) →
    HasCentralCharacter R (linearRepresentation π.action) ω →
    ∃ Θ : R.zeroGroup → ℂ, IsRegularCharacterFunction π χ μ Θ ∧
      ∀ (z : Subgroup.center G) (hz : (z : G) ∈ R.zeroGroup) (g : R.zeroGroup),
        Θ (⟨(z : G), hz⟩ * g) = (ω z : ℂ) * Θ g

end Langlands.RealReductive
