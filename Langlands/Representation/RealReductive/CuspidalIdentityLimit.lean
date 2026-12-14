import Langlands.Representation.RealReductive.CuspidalVanishing
import Langlands.Representation.RealReductive.CompactCartanOrbitalEvaluation
import Langlands.Representation.RealReductive.CompactCartanOrbitalSmoothExtensionProof

/-! # The Harish-Chandra identity limit for cusp forms -/

set_option autoImplicit false
noncomputable section

namespace Langlands.RealReductive

universe u v

/-- The vanishing and identity limit assertions of Wallach I, Theorem 7.6.1. -/
theorem cuspidalIdentityLimit
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup A G) :
    CuspidalIdentityLimitStatement R :=
  cuspidalIdentityLimit_of_orbitalEvaluation
    (cuspidalVanishing R)
    (compactCartanOrbitalSmoothExtension R) (compactCartanOrbitalEvaluation R)

end Langlands.RealReductive
