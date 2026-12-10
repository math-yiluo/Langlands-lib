import Langlands.Representation.RealReductive.HarishChandraModuleExistsProof
import Langlands.Representation.RealReductive.InducedRepresentation

/-! # Smooth representatives in normalized induction -/

set_option autoImplicit false

noncomputable section

universe u v w

namespace Langlands.RealReductive

/-- Smooth `K`-finite vectors in Hilbert normalized induction admit smooth
covariant representatives. The representatives intertwine `K` and express
the derived Lie algebra action by differentiation of left translation. -/
def NormalizedInductionSmoothComparisonStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G) (P : ParabolicPair R)
    (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (ν : P.ComplexDual),
    let π := (P.normalizedInduction σ ν).toFrechet
    ∃ represent : harishChandraSpace R π →ₗ[ℂ] P.normalizedInductionSmooth σ ν,
      (∀ a, P.normalizedInductionEmbed σ ν (represent a) = (a : π.Space)) ∧
      (∀ (k : R.maximalCompact) a,
        represent (harishChandraKAction R π k a) =
          P.normalizedInductionTranslation σ ν (k : G) (represent a)) ∧
      ∀ (X : R.lieAlgebra) (a : harishChandraSpace R π) (g : G),
        HasDerivAt (fun t : ℝ => (represent a).1 ((R.exp (t • X))⁻¹ * g))
          ((represent (harishChandraLieOperator R π X a)).1 g) 0

end Langlands.RealReductive
