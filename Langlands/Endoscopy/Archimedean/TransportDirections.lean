import Langlands.Endoscopy.Archimedean.InductionLimit

/-! # Simultaneous directions for transport of parabolic induction -/

namespace Langlands.Endoscopy.Archimedean.Induction
open Langlands.RealReductive

universe d u

/-- A functional on the target split coordinates pulls back to one ambient functional
for all pairs of corresponding parabolics with the two fixed Levis. -/
def TransportDirectionsStatement : Prop :=
  ∀ {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {R : RealReductiveGroup 𝔸 G} (P₀ Q₀ : ParabolicPair R) (θ : G ≃* G), Continuous θ →
    (∀ m ∈ P₀.leviSubgroup, θ m ∈ Q₀.leviSubgroup) →
    ∀ ξ : Module.Dual ℝ 𝔸, ∃ ζ : Module.Dual ℝ 𝔸,
      ∀ (P Q : ParabolicPair R), P.leviSubgroup = P₀.leviSubgroup →
        Q.leviSubgroup = Q₀.leviSubgroup →
        (∀ n ∈ P.nilradicalSubgroup, θ n ∈ Q.nilradicalSubgroup) →
        ∀ (s : P.inducingSubgroup) (t : Q.inducingSubgroup), θ s = t →
          ξ (Q.splitCoord (Q.inducingLevi t)) = ζ (P.splitCoord (P.inducingLevi s))

end Langlands.Endoscopy.Archimedean.Induction
