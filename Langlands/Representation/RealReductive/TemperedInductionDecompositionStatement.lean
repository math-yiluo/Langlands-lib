import Langlands.Representation.RealReductive.CharacterExpansionData
import Langlands.Representation.RealReductive.InducedRepresentation
import Langlands.Representation.RealReductive.InnerType
import Langlands.Representation.RealReductive.LeviGroup
import Langlands.Representation.RealReductive.Tempered

/-! # The finite decomposition of unitary tempered induction -/

set_option autoImplicit false

open scoped InnerProductSpace

namespace Langlands.RealReductive

open Langlands.Archimedean (linearRepresentation)
open MeasureTheory

universe u v w

/-- For the full real points of a connected reductive group, normalized induction
from an irreducible tempered representation with imaginary exponent is a finite
orthogonal sum of irreducible tempered representations. The induced action and
its summands share the group central and Lie algebra infinitesimal characters.
See Clozel–Delorme 1990, §2.1, printed p. 198, and Wallach 1988, 3.4.9–3.4.12,
printed pp. 85–86. -/
def TemperedInductionDecompositionStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G) (P : ParabolicPair R)
    [MeasurableSpace P.zeroLevi.zeroGroup] [BorelSpace P.zeroLevi.zeroGroup]
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    (μM : Measure P.zeroLevi.zeroGroup) [Measure.IsHaarMeasure μM]
    (μG : Measure R.zeroGroup) [Measure.IsHaarMeasure μG]
    (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (ν : P.ComplexDual),
    R.IsConnectedRealPoints → σ.IsIrreducible → IsTempered P.zeroLevi σ μM →
    (∀ a : P.splitPart, (ν a).re = 0) →
    let induced := P.normalizedInduction σ ν
    ∃ (n : ℕ) (summand : Fin n → HilbertRepresentation.{v, max v w} G)
      (ι : ∀ i, (summand i).Space →ₗᵢ[ℂ] induced.Space)
      (ω : Subgroup.center G →* ℂˣ) (χ : R.envelopingCenter →ₐ[ℂ] ℂ),
      (∀ i g x, ι i ((summand i).action g x) = induced.action g (ι i x)) ∧
      (∀ i j, i ≠ j → ∀ x y, ⟪ι i x, ι j y⟫_ℂ = 0) ∧
      (⨆ i, LinearMap.range (ι i).toLinearMap) = ⊤ ∧
      HasCentralCharacter R (linearRepresentation induced.action) ω ∧
      (∃ X : GKModule.{u, v, max v w} R,
        X.IsOfHilbertRepresentation induced ∧ X.HasInfinitesimalCharacter χ) ∧
      ∀ i, (summand i).IsIrreducible ∧ IsTempered R (summand i) μG ∧
        HasCentralCharacter R (linearRepresentation (summand i).action) ω ∧
        ∃ X : GKModule.{u, v, max v w} R,
          X.IsOfHilbertRepresentation (summand i) ∧ X.HasInfinitesimalCharacter χ

end Langlands.RealReductive
