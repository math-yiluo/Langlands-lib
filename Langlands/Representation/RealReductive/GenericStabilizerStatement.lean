import Langlands.Representation.RealReductive.PrincipalBracketPairingStatement

/-! # A generic character on a nilradical intersection -/

namespace Langlands.RealReductive.ParabolicPair

universe u v

/-- A nonzero intersection of a minimal nilradical with a conjugated
nilradical is detected by every generic infinitesimal character. -/
def GenericStabilizer : Prop :=
  ∀ {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
    [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {R : RealReductiveGroup A G} (B P : ParabolicPair R) (g : G), B.IsMinimal →
    ∀ f : R.lieAlgebra →ₗ[ℝ] ℝ,
      (∀ i : B.simpleRestrictedRoots, ∃ X : R.lieAlgebra, (X : A) ∈ B.rootSpace i.val ∧
        f X ≠ 0) →
      (∀ X Y : R.lieAlgebra, (X : A) ∈ B.nilradical → (Y : A) ∈ B.nilradical →
        f ⁅X, Y⁆ = 0) →
      (∃ X : A, X ∈ B.nilradical ∧ R.ad g⁻¹ X ∈ P.nilradical ∧ X ≠ 0) →
      ∃ X : R.lieAlgebra, (X : A) ∈ B.nilradical ∧ R.ad g⁻¹ X ∈ P.nilradical ∧ f X ≠ 0

end Langlands.RealReductive.ParabolicPair
