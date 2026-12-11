import Langlands.Representation.RealReductive.EulerPoincareMeasure
import Langlands.Representation.RealReductive.KFiniteDistributionAlgebra

/-! # The Lefschetz density is a `K`-finite density -/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

/-- The Lefschetz density of a finite-dimensional representation defines an
element of the `K`-finite distribution algebra. -/
def LefschetzDensityKFiniteStatement : Prop :=
  ∀ {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G) (F : HilbertRepresentation.{v, w} G)
    [FiniteDimensional ℂ F.Space] (θF : F.Space →L[ℂ] F.Space)
    (L : R.complexLieAlgebra →ₗ[ℂ] R.complexLieAlgebra),
      R.IsKFiniteDensity (R.lefschetzDensity F θF L) ∧
      R.densityOperator (R.lefschetzDensity F θF L) ∈ R.kFiniteDistributionAlgebra

end Langlands.RealReductive
