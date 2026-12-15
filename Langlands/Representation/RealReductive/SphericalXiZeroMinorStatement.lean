import Langlands.Representation.RealReductive.ZeroReductiveInnerType
import Langlands.Representation.RealReductive.ConnectedInnerType
import Langlands.Representation.RealReductive.AdjointEndNormed
import Langlands.Representation.RealReductive.SphericalXiAdjointDeterminantStatement

open Module Langlands.RealReductive.AdjointEnd
set_option autoImplicit false
namespace Langlands.RealReductive

universe u v
attribute [local instance] normedRing normedAlgebra normedAlgebraReal completeSpace
  finiteDimensionalReal
attribute [local instance high] normedSpaceReal

/-- Uniform polynomial control after multiplication by the spherical function
for a determinant on the complexified Lie algebra of the norm-one group. -/
def SphericalXiZeroMinorStatement
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G) : Prop :=
  ∀ (h : R.IsInnerType) (d : R.IwasawaCoordinates),
    let E := Module.End ℂ (R.zeroReductive h).complexLieAlgebra
    ∀ (P : E) (S : Set Eˣ) (U : Set E), IsCompact S → IsCompact U →
      ∃ (C : ℝ) (b : ℕ), 0 < C ∧ ∀ (g : R.zeroGroup), ∀ K ∈ S, ∀ H ∈ U,
        ∀ T : Eˣ, K * T = (R.zeroReductive h).complexAdjointUnits g * K →
          Real.sqrt ‖LinearMap.det (1 + (H * T.val - 1) * P)‖ *
            RealReductiveGroup.sphericalXi d (g : G) ≤ C * (1 + R.cartanLength (g : G)) ^ b

end Langlands.RealReductive
