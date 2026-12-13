import Langlands.Representation.RealReductive.RegularOrbitalConstantTermProof
import Langlands.Representation.RealReductive.RegularOrbitalIntegralTemperedReductionProof
import Langlands.Representation.RealReductive.ConstantTermContinuity
import Langlands.Representation.RealReductive.EllipticOrbitalTemperedProof
import Langlands.Representation.RealReductive.EllipticOrbitalWeightReductionProof

/-! # Temperedness of regular orbital integrals -/

namespace Langlands.RealReductive
universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The regular orbital bound by finitely many Schwartz seminorms, via the
averaged constant term and the elliptic weight estimate in the Levi. -/
theorem regularOrbitalIntegralTempered (R : RealReductiveGroup A G) :
    RegularOrbitalIntegralTemperedStatement R :=
  regularOrbitalIntegralTemperedReduction R (regularOrbitalConstantTerm R)
    constantTermContinuity.{u,v} fun P =>
      ellipticOrbitalWeightReduction P.leviGroup (ellipticOrbitalTempered P.leviGroup)

end Langlands.RealReductive
