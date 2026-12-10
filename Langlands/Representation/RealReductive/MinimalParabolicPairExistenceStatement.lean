import Langlands.Representation.RealReductive.AlgebraicMinimalPrincipalSeriesSubrepresentationStatement

/-! # Existence of a minimal parabolic pair -/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

/-- Every linear real reductive group has a minimal parabolic pair: a parabolic pair whose
split part `𝔞` is maximal among the commutative subspaces of `†`-fixed elements of `𝔤`
(Wallach 1988, §2.1.6, printed pp. 44–45). -/
def MinimalParabolicPairExistenceStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G), ∃ P : ParabolicPair R, P.IsMinimal

end Langlands.RealReductive
