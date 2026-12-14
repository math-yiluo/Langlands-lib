import Langlands.Representation.RealReductive.CuspidalVanishingReduction
import Langlands.Representation.RealReductive.SplitOrbitalEvaluation

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

/-- Cusp forms vanish on a full group of inner type without compact Cartans. -/
theorem cuspidalVanishing
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G) : CuspidalVanishingStatement R :=
  cuspidalVanishingReduction R (splitOrbitalEvaluation R.identityComponent)

end Langlands.RealReductive
