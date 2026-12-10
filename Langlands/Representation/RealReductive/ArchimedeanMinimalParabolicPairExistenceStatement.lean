import Langlands.Representation.Archimedean.HolomorphicInducedFamily

/-! # Existence of a minimal parabolic pair -/

namespace Langlands.RealReductive

universe u v

/-- Every linear real reductive group has a parabolic pair whose split part is maximal
abelian in the dagger-fixed Lie directions. This is the pair from a maximal abelian
subspace of `𝔭` and a restricted-regular element, as in Wallach, *Real Reductive Groups I*
(1988), §§2.1.6 and 2.2.6–2.2.7. -/
def ArchimedeanMinimalParabolicPairExistenceStatement : Prop :=
  ∀ {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G),
    ∃ P : ParabolicPair R, Archimedean.IsMinimalParabolicPair P

end Langlands.RealReductive
