import Langlands.Representation.RealReductive.LimitOfDiscreteSeries
import Langlands.Representation.RealReductive.SplitRankOne

/-!
# Existence of nondegenerate limits of discrete series

Knapp's Corollary 12.27 gives an irreducible unitary limit of discrete series for dominant
singular data with analytically integral shift and no orthogonal compact simple root.
-/

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Existence for a prescribed singular parameter** (Knapp 1986, Theorem 12.26 (a), (b),
and Corollary 12.27, printed pp. 460–461). For a connected group, let `𝔱` be a compact Cartan
subalgebra, `Δ` a positive system and `lam` a dominant singular form. If `lam - ρ_Δ` is
the differential of a continuous Cartan character and `lam` pairs nontrivially with every
compact simple root in `Δ`, then the data `(𝔱, lam, Δ)` have an irreducible unitary limit
of discrete series. -/
def NondegenerateLimitExistenceStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  ConnectedSpace G →
    ∀ (𝔱 : LieSubalgebra ℝ R.lieAlgebra) (lam : 𝔱 →ₗ[ℝ] ℂ) (Δ : Set (𝔱 →ₗ[ℝ] ℂ)),
      R.IsCompactCartan 𝔱 → R.IsPositiveSystem 𝔱 Δ → R.IsDominant 𝔱 Δ lam →
      R.IsAnalyticallyIntegral 𝔱 (lam - RealReductiveGroup.rho Δ) →
      ¬ R.IsRegularParameter 𝔱 lam → R.IsNondegenerateParameter 𝔱 lam Δ →
      ∃ δ : HilbertRepresentation.{v, w} G,
        δ.IsIrreducible ∧ δ.IsUnitary ∧ R.IsLimitOfDiscreteSeries 𝔱 lam Δ δ

/-- Existence for a prescribed singular parameter in split rank at most one. -/
def NondegenerateLimitExistenceRankOneStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  R.HasSplitRankAtMostOne → NondegenerateLimitExistenceStatement.{u, v, w} R

end Langlands.RealReductive
