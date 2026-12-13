import Langlands.Representation.RealReductive.EllipticOrbitalWeightReductionProof
import Langlands.Representation.RealReductive.EllipticOrbitalTemperedProof

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

/-- Convergence and compact bounds for a single spherical weight, and continuity of
conjugation integrals of continuous tests with finite order-zero seminorms. -/
theorem ellipticOrbitalWeight {A : Type u} [Ring A] [Algebra ℝ A]
    [FiniteDimensional ℝ A] [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (R : RealReductiveGroup A G) :
    EllipticOrbitalWeightStatement R :=
  ellipticOrbitalWeightReduction R (ellipticOrbitalTempered R)

end Langlands.RealReductive
