import Langlands.Representation.RealReductive.CuspidalRegularMomentReductionProof
import Langlands.Representation.RealReductive.CuspidalIdentityLimit

set_option autoImplicit false
namespace Langlands.RealReductive

universe u v

/-- A cusp form nonzero at the identity detects a compact Cartan and, for connected
    groups, a regular moment on each compact Cartan. -/
theorem cuspidalRegularMoment
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G) : CuspidalRegularMomentStatement R :=
  cuspidalRegularMomentReduction R (cuspidalIdentityLimit R)

end Langlands.RealReductive
