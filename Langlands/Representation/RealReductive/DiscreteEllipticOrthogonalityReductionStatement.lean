import Langlands.Representation.RealReductive.DiscreteCoefficientCuspidalityStatement
import Langlands.Representation.RealReductive.DiscreteEllipticOrthogonalityStatement
import Langlands.Representation.RealReductive.TemperedCharacterWeightIntegrableStatement

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

/-- Elliptic orthogonality from cuspidality of discrete series coefficients and
weighted integrability of tempered characters. -/
def DiscreteEllipticOrthogonalityReductionStatement
    {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G) : Prop :=
  DiscreteCoefficientCuspidalityStatement.{u,v,w} R →
  (∀ [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup],
    TemperedCharacterWeightIntegrableStatement.{u,v,w} R) →
  DiscreteEllipticOrthogonalityStatement.{u,v,w} R

end Langlands.RealReductive
