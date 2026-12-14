import Langlands.Representation.RealReductive.CentrallyFiniteFunctionConstantTermProof
import Langlands.Representation.RealReductive.DiscreteCoefficientCuspidalityReduction
import Langlands.Representation.RealReductive.SquareIntegrableCoefficientDecayProof

/-! # Cuspidality of inverse discrete-series coefficients -/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

/-- On a full group, inverse coefficients of two compact-finite vectors in an
irreducible discrete series are cusp forms. -/
theorem discreteCoefficientCuspidality
    {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G) : DiscreteCoefficientCuspidalityStatement.{u,v,w} R := by
  refine discreteCoefficientCuspidalityReduction R ?_ ?_
  · intro _ _
    exact squareIntegrableCoefficientDecay R
  · exact fun P => P.centrallyFiniteFunctionConstantTerm

end Langlands.RealReductive
