import Langlands.Representation.RealReductive.BlattnerModel

noncomputable section

set_option autoImplicit false

open scoped TensorProduct

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

/-- The unnormalized eigenvalues on the first nilradical quotient of a unitary
module have nonnegative real part on every closed positive ray. -/
def UnitaryCoinvariantBoundStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G) [ConnectedSpace G]
    (X : GKModule.{u, v, w} R), X.IsIrreducible → X.IsAdmissible →
    R.harishChandraPair.IsUnitarizable X.compactAction X.lieAction →
    ∀ (P : ParabolicPair R), P.IsMinimal →
    ∀ H ∈ P.closedPositiveChamber, ∀ (f : X.Space →ₗ[ℂ] ℂ),
      f ≠ 0 → X.nilradicalPower P 1 ≤ f.ker → ∀ c : ℂ,
      (∀ x : X.Space,
        f (X.lieAction ((1 : ℂ) ⊗ₜ[ℝ] (⟨(H : 𝔸), P.splitPart_le H.2⟩ : R.lieAlgebra)) x) =
          c * f x) → 0 ≤ c.re

end Langlands.RealReductive
