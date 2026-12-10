import Langlands.Representation.RealReductive.AlgebraicMinimalPrincipalSeriesSubrepresentationStatement

/-! # Finiteness of minimal principal-series parameters -/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

/-- At a prescribed infinitesimal character in inner type, a fixed minimal
parabolic has a finite list of principal-series inducing data, up to
equivalence of the inducing representation at the same complex exponent. -/
def MinimalPrincipalSeriesParameterFinitenessStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G), R.IsInnerType →
    ∀ (P : ParabolicPair R), P.IsMinimal →
    ∀ χ : R.envelopingCenter →ₐ[ℂ] ℂ,
      ∃ (m : ℕ) (reps : Fin m → MinimalPrincipalSeriesData.{u, v, w} P),
        (∀ i, ∃ Y : (reps i).HarishChandraModule,
          HasSpecifiedInfinitesimalCharacter R Y.lieAction χ) ∧
        ∀ (d : MinimalPrincipalSeriesData.{u, v, w} P) (Y : d.HarishChandraModule),
          HasSpecifiedInfinitesimalCharacter R Y.lieAction χ →
          ∃ i, d.exponent = (reps i).exponent ∧ d.inducing.IsEquivalent (reps i).inducing

end Langlands.RealReductive
