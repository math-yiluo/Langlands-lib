import Langlands.Representation.RealReductive.LieAlgebra

/-! # A complex structure compatible with the compact real form -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.RealReductiveGroup

variable {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type*} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}

/-- A real Lie algebra complex structure making the bracket complex bilinear
and the dagger conjugate-linear. -/
structure CompatibleComplexStructure (R : RealReductiveGroup A G) where
  J : Module.End ℝ R.lieAlgebra
  sq (X : R.lieAlgebra) : J (J X) = -X
  bracket (X Y : R.lieAlgebra) : ⁅J X,Y⁆ = J ⁅X,Y⁆
  dagger (X : R.lieAlgebra) : R.daggerLie (J X) = -J (R.daggerLie X)

namespace CompatibleComplexStructure
variable (C : R.CompatibleComplexStructure)

theorem bracket_right (X Y : R.lieAlgebra) : ⁅X,C.J Y⁆ = C.J ⁅X,Y⁆ := by
  rw [← lie_skew, C.bracket, ← lie_skew X, map_neg]

theorem bracket_both (X Y : R.lieAlgebra) : ⁅C.J X,C.J Y⁆ = -⁅X,Y⁆ := by
  rw [C.bracket, C.bracket_right, C.sq]

end CompatibleComplexStructure
end Langlands.RealReductive.RealReductiveGroup
