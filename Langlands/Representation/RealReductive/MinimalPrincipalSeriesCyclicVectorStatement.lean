import Langlands.Representation.RealReductive.AlgebraicMinimalPrincipalSeriesSubrepresentationStatement

/-! # A cyclic vector of a minimal principal series deep in the positive chamber -/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

/-- **A minimal principal series with exponent deep in the positive chamber has a cyclic smooth
`K`-finite vector** (Wallach 1988, 5.3.1–5.3.4, printed pp. 144–148, and Theorem 5.4.1 (1) with
its proof in 5.4.2, printed pp. 149–150). Let `R` be a linear real reductive group of inner
type, `P` a minimal parabolic pair and `d` the data of a minimal principal series: an
irreducible unitary finite-dimensional representation of the zero Levi subgroup and a complex
exponent `ν = d.exponent`. If `Re (ν - ρ)` is strictly positive on the trace-form duals of the
positive roots (`ν - ρ ∈ P.positiveConeTranslate 0`), then some smooth `K`-finite vector `v` of
the induced representation has a dense `G`-span: the closure of the linear span of the vectors
`g v`, `g ∈ G`, is the whole space. -/
def MinimalPrincipalSeriesCyclicVectorStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G), R.IsInnerType →
    ∀ (P : ParabolicPair R), P.IsMinimal →
    ∀ (d : MinimalPrincipalSeriesData.{u, v, w} P),
      d.exponent - ParabolicPair.ComplexDual.ofReal (P := P) P.rho ∈
          P.positiveConeTranslate 0 →
        ∃ x ∈ harishChandraSpace R d.frechetRepresentation,
          (Submodule.span ℂ
              (Set.range fun g : G => d.frechetRepresentation.action g x)).topologicalClosure =
            ⊤

end Langlands.RealReductive
