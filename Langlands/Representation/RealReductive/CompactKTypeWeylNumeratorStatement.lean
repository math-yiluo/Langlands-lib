import Langlands.Representation.RealReductive.CompactKHighestWeight
import Langlands.Representation.RealReductive.CompactCartanLowestKTypeDominance
import Langlands.Representation.RealReductive.IndexDensity

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

open RealReductiveGroup

/-- The finite Weyl numerator of a differentiable irreducible compact type. -/
def CompactKTypeWeylNumeratorStatement
    {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G) : Prop :=
  ConnectedSpace G →
  ∀ (𝔱 : LieSubalgebra ℝ R.lieAlgebra) (h𝔱 : R.IsCompactCartan 𝔱),
  ∀ P : Set (𝔱 →ₗ[ℝ] ℂ), R.IsPositiveSystem 𝔱 P →
  ∀ (V : Type w) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
    (σ : Representation ℂ R.maximalCompact V)
    (δ : R.kAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V), R.IsKTypeDifferential σ δ →
    (∀ U : Submodule ℂ V, (∀ k, ∀ x ∈ U, σ k x ∈ U) → U = ⊥ ∨ U = ⊤) →
  let C := R.compactPositiveRoots P
  ∃ c : (𝔱 →ₗ[ℝ] ℂ) → ℂ, (Function.support c).Finite ∧
    (∀ ν, ¬ R.IsAnalyticallyIntegral 𝔱 ν → c ν = 0) ∧
    (∀ ν, R.IsCompactCartanDominantIntegralWeight 𝔱 P ν →
      c ν = (Module.finrank ℂ (R.compactCartanKHighestWeightSpace h𝔱 P δ ν) : ℂ)) ∧
    (∀ α, IsSimpleRoot C α → ∀ ν, R.IsAnalyticallyIntegral 𝔱 ν →
      c (R.compactCartanReflectWeight α (ν + rho C) - rho C) = -c ν) ∧
    ∀ (X : 𝔱) (k : R.maximalCompact), (k : G) = R.exp X →
      LinearMap.trace ℂ V (σ k) * ∏ᶠ α ∈ C, (1 - Complex.exp (-α X)) =
        ∑ᶠ ν, c ν * Complex.exp (ν X)

end Langlands.RealReductive
