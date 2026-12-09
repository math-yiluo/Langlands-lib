import Langlands.Representation.RealReductive.SplitComponent

/-! # The exponential law along a single Lie algebra direction -/

noncomputable section

namespace Langlands.RealReductive.RealReductiveGroup

open Langlands.LinearLieGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

/-- One-parameter subgroups: `exp ((s + t) X) = exp (s X) exp (t X)`. -/
theorem exp_add_smul (X : R.lieAlgebra) (s t : ℝ) :
    R.exp ((s + t) • X) = R.exp (s • X) * R.exp (t • X) := by
  rw [add_smul]
  exact R.exp_add_of_commute ((Commute.refl (X : 𝔸)).smul_left s |>.smul_right t)

end Langlands.RealReductive.RealReductiveGroup
