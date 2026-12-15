import Langlands.Representation.RealReductive.ZeroReductive
import Langlands.Representation.RealReductive.ConnectedInnerType
import Langlands.Representation.RealReductive.AdjointEndNormed
import Langlands.Representation.RealReductive.SphericalFunction

open Module Langlands.LinearLieGroup Langlands.RealReductive.AdjointEnd
set_option autoImplicit false
namespace Langlands.RealReductive

universe u v
attribute [local instance] normedRing normedAlgebra normedAlgebraReal completeSpace
  finiteDimensionalReal
attribute [local instance high] normedSpaceReal

/-- A common exponential bound in the length shell for the defining and
norm-one adjoint representations and their inverses. -/
def CartanLengthMatrixBoundsStatement
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G) : Prop :=
  letI := moduleNormedRing A
  ∀ (h : R.IsInnerType) (_ : R.IwasawaCoordinates),
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (n : ℕ) (g : R.zeroGroup), R.cartanLength (g : G) < n + 1 →
      let u := R.toUnits (g : G)
      let M := (R.zeroReductive h).complexAdjointUnits g
      let C := Real.exp (B * (n + 1 : ℝ))
      ‖u.val‖ ≤ C ∧ ‖(u⁻¹).val‖ ≤ C ∧ ‖M.val‖ ≤ C ∧ ‖(M⁻¹).val‖ ≤ C

end Langlands.RealReductive
