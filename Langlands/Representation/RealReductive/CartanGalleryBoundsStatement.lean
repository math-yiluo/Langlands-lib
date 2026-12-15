import Langlands.Representation.RealReductive.CartanGalleryProductStatement
import Langlands.Representation.RealReductive.AdjointEndNormed

open Module Langlands.RealReductive.AdjointEnd
set_option autoImplicit false
namespace Langlands.RealReductive

universe u v
attribute [local instance] normedRing normedAlgebra normedAlgebraReal completeSpace
  finiteDimensionalReal
attribute [local instance high] normedSpaceReal

/-- The accumulated left multipliers of a fixed gallery lie in a compact set,
and the parameters grow at most linearly in the initial operator norm. -/
def CartanGalleryBoundsStatement
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G) : Prop :=
  ∀ (h : LieSubalgebra ℝ R.lieAlgebra) (B : R.CartanRootFrame h)
    (f : Dual ℝ (h →ₗ[ℝ] ℂ)) (W : B.Gallery f),
    let E := Module.End ℂ R.complexLieAlgebra
    ∃ (S : Set E) (C : ℝ), IsCompact S ∧ 0 < C ∧
      ∀ (T : E) (D : W.Run T),
        (∀ j ≤ W.n, ∃ H ∈ S, D.op j = H * T) ∧
        ∀ i, ‖D.param i‖ ≤ C * (1 + ‖T‖)

end Langlands.RealReductive
