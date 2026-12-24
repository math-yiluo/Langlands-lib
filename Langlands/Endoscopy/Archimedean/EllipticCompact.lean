import Langlands.Endoscopy.Archimedean.NormalizerSplit
import Langlands.Representation.Archimedean.SmoothVectors

/-! # Compact types in normalized induction from elliptic parameters -/

noncomputable section
open Langlands.RealReductive Langlands.Archimedean

namespace Langlands.Endoscopy.Archimedean

universe u v w d k

/-- A continuous finite-dimensional compact representation detects only
finitely many elliptic indices at zero split central character, even allowing
all parabolics with the given Levi and arbitrary complex exponents. -/
def EllipticCompactStatement : Prop :=
  ∀ {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {R : RealReductiveGroup 𝔸 G} (P₀ : ParabolicPair R)
    {X : Type v} (B : TwistedSpace G X) (δ : X) (θ : R.lieAlgebra ≃ₗ⁅ℝ⁆ R.lieAlgebra),
    R.IsInnerType → (∀ Y, B.ad δ (R.exp Y) = R.exp (θ Y)) →
    (∀ Z ∈ R.lieSplitComponent, θ Z ∈ R.lieSplitComponent) →
    (∃ n : ℕ, 0 < n ∧ ∀ z ∈ Subgroup.center G, (B.ad δ)^[n] z = z) →
    ∀ (ω : G →* ℂ), (∀ g, ‖ω g‖ = 1) →
      ∀ {I : Type k} (s : EllipticSection.{u,v,w,d,k} P₀ B ω I)
        (m : ℕ) (τ : R.maximalCompact →* Matrix (Fin m) (Fin m) ℂ), Continuous τ →
        {i : I | ∃ (P : ParabolicPair R) (h : P.leviSubgroup = (s.rep i).val.levi)
          (ν : P.ComplexDual), intertwiners (P.normalizedInduction
            (((s.rep i).val.onLevi P h).restrictToZeroLevi P) ν).action
              R.maximalCompact m τ ≠ ⊥}.Finite

end Langlands.Endoscopy.Archimedean
