import Langlands.Representation.RealReductive.EllipticOrbitalTemperedStatement
import Langlands.Representation.RealReductive.EllipticOrbitalWeightStatement

set_option autoImplicit false
namespace Langlands.RealReductive

universe u v

/-- Uniform Schwartz seminorm estimates for nonnegative compactly supported tests
imply the weight bound and continuity on the elliptic regular locus. -/
def EllipticOrbitalWeightReductionStatement {A : Type u} [Ring A] [Algebra ℝ A]
    [FiniteDimensional ℝ A] [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (R : RealReductiveGroup A G) : Prop :=
  EllipticOrbitalTemperedStatement R → EllipticOrbitalWeightStatement R

end Langlands.RealReductive
