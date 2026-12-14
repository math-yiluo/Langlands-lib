import Langlands.Representation.RealReductive.CartanRootMultiplicity
import Langlands.LinearAlgebra.WeightedBasisLie

open Module Langlands.LinearAlgebra.WeightedBasis

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

namespace RealReductiveGroup

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

/-- A root basis with explicit coordinates for the weight spaces and all their
real linear gradings. The zero label may occur with multiplicity. -/
structure CartanRootFrame (h : LieSubalgebra ℝ R.lieAlgebra) where
  b : Basis (Fin (finrank ℂ R.complexLieAlgebra)) ℂ R.complexLieAlgebra
  root : Fin (finrank ℂ R.complexLieAlgebra) → (h →ₗ[ℝ] ℂ)
  mem : ∀ i, b i ∈ R.cartanRootSpace h (root i)
  space : ∀ α, R.cartanRootSpace h α = supp b (fun i => root i = α)
  unique : ∀ α, R.IsCartanRoot h α → ∃! i, root i = α
  separates : ∃ f : Dual ℝ (h →ₗ[ℝ] ℂ), Set.InjOn f (insert 0 (Set.range root))
  graded : ∀ f : Dual ℝ (h →ₗ[ℝ] ℂ), IsGradedBracket b (f ∘ root)
  dagger : ∀ (f : Dual ℝ (h →ₗ[ℝ] ℂ)) x, x ∈ Fgt b (-(f ∘ root)) 0 →
    R.complexDagger x ∈ Fge b (f ∘ root) 0
  fixed : ∀ (g : R.cartanSubgroup h) i, root i = 0 →
    R.complexAdjoint ((g : R.zeroGroup) : G) (b i) = b i
  diagonal : ∀ (g : R.cartanSubgroup h) i, root i ≠ 0 →
    R.complexAdjoint ((g : R.zeroGroup) : G) (b i) = (R.cartanRootCharacter h (root i) g : ℂ) • b i

end RealReductiveGroup

/-- Every θ-stable Cartan has a root basis giving compatible flag gradings. -/
def CartanRootFrameStatement
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup A G) : Prop :=
  ∀ h : LieSubalgebra ℝ R.lieAlgebra, R.IsThetaStableCartan h → Nonempty (R.CartanRootFrame h)

end Langlands.RealReductive
