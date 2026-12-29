import Langlands.Representation.RealReductive.MinimalParabolicSimpleCoordinates

/-! # The bracket pairing of a generic nilradical character -/

namespace Langlands.RealReductive.ParabolicPair

universe u v

/-- For the grading with every simple root of degree one, a linear form
killing nilradical brackets and nonzero on each simple root space gives a
left nondegenerate graded bracket pairing. -/
def PrincipalBracketPairing : Prop :=
  ∀ {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
    [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {R : RealReductiveGroup A G} (P : ParabolicPair R), P.IsMinimal →
    ∀ f : R.lieAlgebra →ₗ[ℝ] ℝ,
      (∀ i : P.simpleRestrictedRoots, ∃ X : R.lieAlgebra, (X : A) ∈ P.rootSpace i.val ∧
        f X ≠ 0) →
      (∀ X Y : R.lieAlgebra, (X : A) ∈ P.nilradical → (Y : A) ∈ P.nilradical →
        f ⁅X, Y⁆ = 0) →
      ∀ d : P.centralSplitOrthogonal, (∀ i : P.simpleRestrictedRoots, i.val d.val = 1) →
        let D : R.lieAlgebra := ⟨d.val, P.splitPart_le d.val.property⟩
        (∀ k : ℤ, 0 < k → ∀ X : R.lieAlgebra, ⁅D, X⁆ = (k : ℝ) • X → (X : A) ∈ P.nilradical) ∧
        (∀ k : ℤ, 1 < k → ∀ X : R.lieAlgebra, ⁅D, X⁆ = (k : ℝ) • X → f X = 0) ∧
        (∀ k : ℤ, 0 < k → ∀ X : R.lieAlgebra, ⁅D, X⁆ = (k : ℝ) • X → X ≠ 0 →
          ∃ Y : R.lieAlgebra, ⁅D, Y⁆ = ((1 - k : ℤ) : ℝ) • Y ∧ f ⁅X, Y⁆ ≠ 0)

end Langlands.RealReductive.ParabolicPair
