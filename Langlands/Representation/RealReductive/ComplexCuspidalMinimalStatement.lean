import Langlands.Representation.RealReductive.Levi
import Langlands.Representation.RealReductive.AlgebraicMinimalPrincipalSeriesSubrepresentationStatement

/-! # Cuspidal parabolic pairs in complex groups -/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

/-- For a realization with a Lie algebra stable under `I` and dagger anticommuting with `I`,
every cuspidal parabolic pair has maximal split part. -/
def ComplexCuspidalMinimalStatement : Prop :=
  ∀ (A : Type u) [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup A G) (P : ParabolicPair R) [Algebra ℂ A],
    (∀ X ∈ R.lieAlgebra, Complex.I • X ∈ R.lieAlgebra) →
    (∀ X : A, R.dagger (Complex.I • X) = -(Complex.I • R.dagger X)) →
    P.IsCuspidal → P.IsMinimal

end Langlands.RealReductive
