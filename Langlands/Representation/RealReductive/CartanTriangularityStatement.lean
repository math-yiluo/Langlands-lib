import Langlands.Representation.RealReductive.CartanRootFrameStatement

open Module Langlands.LinearAlgebra.WeightedBasis
set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

namespace RealReductiveGroup.CartanRootFrame

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {h : LieSubalgebra ℝ R.lieAlgebra}

/-- The complex Cartan is fixed modulo strictly positive weights. -/
def FixesModuloPositive (B : R.CartanRootFrame h) (f : Dual ℝ (h →ₗ[ℝ] ℂ))
    (T : Module.End ℂ R.complexLieAlgebra) : Prop :=
  ∀ y ∈ R.cartanRootSpace h 0, T y - y ∈ Fgt B.b (f ∘ B.root) 0

end RealReductiveGroup.CartanRootFrame

/-- A triangularity test on the Cartan alone, and its application to conjugated
Cartan elements in a separating grading. -/
def CartanTriangularityStatement
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup A G) : Prop :=
  ∀ h : LieSubalgebra ℝ R.lieAlgebra, R.IsThetaStableCartan h →
  ∀ (B : R.CartanRootFrame h) (f : Dual ℝ (h →ₗ[ℝ] ℂ)),
    let L := R.complexLieAlgebra
    let w := f ∘ B.root
    (∀ T : Module.End ℂ L, (∀ x y, T ⁅x, y⁆ = ⁅T x, T y⁆) → B.FixesModuloPositive f T →
      IsUpper B.b w T ∧ (∀ α, ∀ x ∈ R.cartanRootSpace h α, gr B.b w T x ∈ R.cartanRootSpace h α) ∧
      ∀ y ∈ R.cartanRootSpace h 0, gr B.b w T y = y) ∧
    (Set.InjOn f (insert 0 (Set.range B.root)) → ∀ (p : (Module.End ℂ L)ˣ),
      IsUpper B.b w p → ∀ g : R.cartanSubgroup h,
      let D : Module.End ℂ L := R.complexAdjoint ((g : R.zeroGroup) : G)
      let T : Module.End ℂ L := p.val * D * (p⁻¹).val
      B.FixesModuloPositive f T ∧ IsUpper B.b w T ∧ gr B.b w T = D)

end Langlands.RealReductive
