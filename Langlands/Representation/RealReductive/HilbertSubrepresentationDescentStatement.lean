import Langlands.Representation.RealReductive.InducedInfinitesimalCharacterStatement
import Langlands.Representation.RealReductive.Tempered

/-!
# Descent along a Hilbert subrepresentation
-/

set_option autoImplicit false

namespace Langlands.RealReductive

open Langlands.Archimedean (linearRepresentation)
open MeasureTheory

universe u v w w'

/-- Along an equivariant complex-linear isometry, temperedness, the group
central character, and the infinitesimal character pass to the domain. -/
def HilbertSubrepresentationDescentStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G)
    (π : HilbertRepresentation.{v, w} G) (τ : HilbertRepresentation.{v, w'} G)
    (ι : π.Space →ₗᵢ[ℂ] τ.Space),
    (∀ g x, ι (π.action g x) = τ.action g (ι x)) →
    (∀ [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup] (μ : Measure R.zeroGroup),
      IsTempered R τ μ → IsTempered R π μ) ∧
    (∀ ω : Subgroup.center G →* ℂˣ,
      HasCentralCharacter R (linearRepresentation τ.action) ω →
        HasCentralCharacter R (linearRepresentation π.action) ω) ∧
    (∀ χ : R.envelopingCenter →ₐ[ℂ] ℂ,
      HasInfinitesimalCharacterOnHarishChandraModule R τ.toFrechet χ →
        HasInfinitesimalCharacterOnHarishChandraModule R π.toFrechet χ)

end Langlands.RealReductive
