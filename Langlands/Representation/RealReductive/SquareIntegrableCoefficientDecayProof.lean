import Langlands.Representation.RealReductive.CoefficientAsymptoticsProof
import Langlands.Representation.RealReductive.SquareIntegrableCoefficientDecayReduction

/-! # Harish-Chandra estimates for square-integrable coefficients -/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G) [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]

/-- Square integrability on the zero group implies all order-zero Harish-Chandra estimates
for compact-bifinite, centre-finite coefficients under unitarity on the maximal compact subgroup. -/
theorem squareIntegrableCoefficientDecay : SquareIntegrableCoefficientDecayStatement.{u,v,w} R :=
  squareIntegrableCoefficientDecay_of_asymptotics R coefficientAsymptotics

end Langlands.RealReductive
