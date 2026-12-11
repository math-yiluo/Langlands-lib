import Langlands.Representation.RealReductive.AlgebraicMinimalPrincipalSeriesSubrepresentationStatement

/-! # The algebraic subquotient theorem for a minimal parabolic -/

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w w'

/-- In inner type, every irreducible algebraic `(𝔤_ℂ, K)`-module is a subquotient of the
Harish-Chandra module of a principal series for a fixed minimal parabolic: a module `W`
injects into the principal series module and surjects onto the given module, both maps
intertwining the compact and Lie algebra actions. -/
def AlgebraicSubquotientTheoremStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G), R.IsInnerType →
    ∀ (P : ParabolicPair R), P.IsMinimal →
    ∀ (X : GKModule.{u, v, w} R), X.IsIrreducible →
      ∃ (d : MinimalPrincipalSeriesData.{u, v, w'} P) (Y : d.HarishChandraModule)
        (W : GKModule.{u, v, max v w'} R) (i : W.Space →ₗ[ℂ] Y.toGKModule.Space)
        (q : W.Space →ₗ[ℂ] X.Space),
        W.IsIntertwiner Y.toGKModule i ∧ Function.Injective i ∧
          W.IsIntertwiner X q ∧ Function.Surjective q

end Langlands.RealReductive
