import Langlands.Representation.RealReductive.RegularOrbitalConstantTermStatement
import Langlands.Representation.RealReductive.RegularOrbitalIntegralTemperedStatement
import Langlands.Representation.RealReductive.ConstantTermContinuityStatement
import Langlands.Representation.RealReductive.EllipticOrbitalWeightStatement

/-! # The regular tempered bound from constant terms and the elliptic weight estimate -/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

/-- The nonnegative orbital constant term formula, continuity of the constant term,
and the elliptic orbital weight estimate on Levi groups imply the tempered bound
for regular orbital integrals. -/
def RegularOrbitalIntegralTemperedReductionStatement {A : Type u} [Ring A] [Algebra ℝ A]
    [FiniteDimensional ℝ A] [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G) : Prop :=
  RegularOrbitalConstantTermStatement R → ConstantTermContinuityStatement.{u,v} →
  (∀ P : ParabolicPair R, EllipticOrbitalWeightStatement P.leviGroup) →
    RegularOrbitalIntegralTemperedStatement R

end Langlands.RealReductive
