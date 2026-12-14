import Langlands.Representation.RealReductive.AdjointFlagSectionsStatement
import Langlands.Representation.RealReductive.ConnectedInnerType
import Langlands.Representation.RealReductive.ExponentialComparison

open Langlands.LinearLieGroup Module NormedSpace Topology Filter
open Langlands.RealReductive.AdjointEnd Langlands.RealReductive.AdjointCentralizer
open Langlands.LinearAlgebra.WeightedBasis
open scoped Manifold ContDiff

set_option autoImplicit false
namespace Langlands.RealReductive

universe u v w

attribute [local instance] normedRing normedAlgebra normedAlgebraReal completeSpace
  finiteDimensionalReal
attribute [local instance high] normedSpaceReal

/-- Finite local flag representatives for conjugates of regular Cartan elements.
The negative coordinate is bounded at the base point in a fixed compact set. -/
def RegularFlagLiftStatement
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G) : Prop :=
  letI : NormedRing A := moduleNormedRing A
  letI : NormedAlgebra ℝ A := moduleNormedAlgebra A
  letI : CompleteSpace A := moduleNormedRing_completeSpace A
  letI : ChartedSpace R.lieAlgebra G := R.expChartedSpace
  let L := R.complexLieAlgebra
  let E := Module.End ℂ L
  let H := centralizerGroup L (LieAlgebra.center ℂ L : Set L) ∅
  R.IsInnerType → R.zeroGroup = ⊤ →
  ∀ (ι : Type w) [Fintype ι] (b : Basis ι ℂ L) (w : ι → ℝ), IsGradedBracket b w →
    (∀ x ∈ Fgt b (-w) 0, R.complexDagger x ∈ Fge b w 0) →
    ∃ (s : Finset H) (S : Set E), IsCompact S ∧
      ∀ h : LieSubalgebra ℝ R.lieAlgebra, R.IsCartanSubalgebra h →
      ∀ g : G, R.IsRegular g → (∀ Z ∈ h, R.adjoint g Z = Z) → ∀ x : G,
        let a := x * g * x⁻¹
        ∃ k ∈ s, ∃ (U : G → E) (d : G → R.cartanSubgroup h),
          ContMDiffAt 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, E) 1 U a ∧ U a ∈ S ∧
          ((d a : R.zeroGroup) : G) = g ∧
          ∀ᶠ z in 𝓝 a, (∃ X ∈ Fgt b (-w) 0, LieAlgebra.ad ℂ L X = U z) ∧
            ∃ p : H, IsUpper b w p.val ∧
              let K := k.val * expUnit E (U z)
              K⁻¹ * R.complexAdjointUnits z * K =
                p.val * R.complexAdjointUnits ((d z : R.zeroGroup) : G) * p.val⁻¹

end Langlands.RealReductive
