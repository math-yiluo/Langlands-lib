import Langlands.Representation.RealReductive.CuspidalIdentityLimitStatement
import Langlands.Representation.RealReductive.CuspidalRegularMomentStatement

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

/-- The Fourier and compact Weyl group step from the cusp identity limit to regular moments. -/
def CuspidalRegularMomentReductionStatement
    {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G) : Prop :=
  CuspidalIdentityLimitStatement R → CuspidalRegularMomentStatement R


end Langlands.RealReductive
