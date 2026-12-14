import Langlands.Representation.RealReductive.CartanTriangularityStatement

open Module Langlands.LinearAlgebra.WeightedBasis
set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

namespace RealReductiveGroup.CartanRootFrame

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {h : LieSubalgebra ℝ R.lieAlgebra}
  (B : R.CartanRootFrame h)

/-- A root vector from the basis, completed to an sl₂ triple. -/
structure RootTriple (i : Fin (finrank ℂ R.complexLieAlgebra)) where
  nonzero : B.root i ≠ 0
  H : R.complexLieAlgebra
  F : R.complexLieAlgebra
  memH : H ∈ R.cartanRootSpace h 0
  memF : F ∈ R.cartanRootSpace h (-B.root i)
  triple : IsSl2Triple H (B.b i) F
  pair : ∀ Y ∈ R.cartanRootSpace h 0, ∃ a : ℂ, ⁅Y, B.b i⁆ = a • B.b i ∧ ⁅Y, F⁆ = -(a • F)

/-- The parameter of the positive root subgroup in the rank-one quotient. -/
noncomputable def RootTriple.parameter {B : R.CartanRootFrame h} {i} (q : B.RootTriple i)
    (T : Module.End ℂ R.complexLieAlgebra) : ℂ :=
  -(B.b.repr (T q.H - q.H) i) / 2

end RealReductiveGroup.CartanRootFrame

/-- In a grading on a wall, the action on the Cartan modulo strictly positive
weights is a single root translation. -/
def CartanWallFactorStatement
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup A G) : Prop :=
  ∀ h : LieSubalgebra ℝ R.lieAlgebra, R.IsThetaStableCartan h →
  ∀ (B : R.CartanRootFrame h) (i : Fin (finrank ℂ R.complexLieAlgebra)),
    (B.root i ≠ 0 → Nonempty (B.RootTriple i)) ∧
    ∀ (q : B.RootTriple i) (f d : Dual ℝ (h →ₗ[ℝ] ℂ)), d (B.root i) = 0 →
      (∀ j, 0 < f (B.root j) → j = i ∨ 0 < d (B.root j)) →
      ∀ T : Module.End ℂ R.complexLieAlgebra, (∀ x y, T ⁅x, y⁆ = ⁅T x, T y⁆) →
      B.FixesModuloPositive f T → ∀ Y ∈ R.cartanRootSpace h 0, ∀ a : ℂ,
      ⁅Y, B.b i⁆ = a • B.b i →
      T Y - (Y - (q.parameter T * a) • B.b i) ∈ Fgt B.b (d ∘ B.root) 0

end Langlands.RealReductive
