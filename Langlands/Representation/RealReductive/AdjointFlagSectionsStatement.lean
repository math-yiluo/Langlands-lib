import Langlands.Representation.RealReductive.AdjointCentralizerGroup
import Langlands.Representation.RealReductive.CartanRootCharacterDuality
import Langlands.LinearAlgebra.WeightedBasisLie

open Langlands.LinearLieGroup Module NormedSpace Topology Filter
open Langlands.RealReductive.AdjointEnd Langlands.RealReductive.AdjointCentralizer
open Langlands.LinearAlgebra.WeightedBasis

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

attribute [local instance] normedRing normedAlgebra normedAlgebraReal completeSpace
  finiteDimensionalReal
attribute [local instance high] normedSpaceReal

/-- Finite representatives of flags of the complex adjoint group in a grading
compatible with the bracket and the conjugate-linear dagger. -/
def AdjointFlagSectionsStatement
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G) : Prop :=
  let L := R.complexLieAlgebra
  let H := centralizerGroup L (LieAlgebra.center ℂ L : Set L) ∅
  innerAutomorphismGroup L ≤ H ∧
  ∀ (ι : Type w) [Fintype ι] (b : Basis ι ℂ L) (w : ι → ℝ), IsGradedBracket b w →
    (∀ x ∈ Fgt b (-w) 0, R.complexDagger x ∈ Fge b w 0) →
    ∃ (s : Finset H) (S : Set (Module.End ℂ L)), IsCompact S ∧
      ∀ g : H, g.val ∈ innerAutomorphismGroup L → ∃ k ∈ s,
        ∃ α : Module.End ℂ L → Module.End ℂ L,
          ContDiffAt ℝ 1 α (g.val : Module.End ℂ L) ∧ α g.val ∈ S ∧
          ∀ᶠ y in 𝓝 g, (∃ x ∈ Fgt b (-w) 0, LieAlgebra.ad ℂ L x = α y.val) ∧
            ∃ p : H, IsUpper b w p.val ∧ k.val * expUnit (Module.End ℂ L) (α y.val) * p.val = y.val

end Langlands.RealReductive
