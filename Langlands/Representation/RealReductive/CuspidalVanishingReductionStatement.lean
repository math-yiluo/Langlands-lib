import Langlands.Representation.RealReductive.CuspidalVanishingStatement
import Langlands.Representation.RealReductive.SplitOrbitalEvaluationStatement

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

/-- It suffices to evaluate Schwartz functions with vanishing split orbital integrals
at the identity of the connected component. -/
def CuspidalVanishingReductionStatement
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G) : Prop :=
  SplitOrbitalEvaluationStatement R.identityComponent → CuspidalVanishingStatement R

end Langlands.RealReductive
