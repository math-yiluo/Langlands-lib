import Langlands.Representation.RealReductive.ParabolicEvaluation

/-! # The possible actions of twisted normalizers on the split part -/

noncomputable section
open Langlands.RealReductive

namespace Langlands.Endoscopy.Archimedean

universe d u

/-- Restrictions of real Lie automorphisms to the split part of a parabolic
pair, for a prescribed action on the centre of the ambient Lie algebra. -/
def splitActions {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
    (P : ParabolicPair R) (θ : R.lieAlgebra ≃ₗ⁅ℝ⁆ R.lieAlgebra) : Set (Module.End ℝ P.splitPart) :=
  {A | ∃ φ : R.lieAlgebra ≃ₗ⁅ℝ⁆ R.lieAlgebra,
    (∀ Z ∈ LieAlgebra.center ℝ R.lieAlgebra, φ Z = θ Z) ∧
    ∀ Y, φ (P.splitLieMap Y) = P.splitLieMap (A Y)}

/-- There are finitely many restrictions for each central action. A periodic
central action forces every restriction to be periodic. -/
def SplitActionsStatement : Prop :=
  ∀ {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
    (P : ParabolicPair R) (θ : R.lieAlgebra ≃ₗ⁅ℝ⁆ R.lieAlgebra),
    (splitActions P θ).Finite ∧
    ((∃ n : ℕ, 0 < n ∧ ∀ Z ∈ LieAlgebra.center ℝ R.lieAlgebra, θ^[n] Z = Z) →
      ∀ A ∈ splitActions P θ, ∃ m : ℕ, 0 < m ∧ ∀ Y, A^[m] Y = Y)

end Langlands.Endoscopy.Archimedean
