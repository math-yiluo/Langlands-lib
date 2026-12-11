import Langlands.Representation.RealReductive.NondegenerateLimitTemperedStatement

/-!
# Unitary limits of discrete series with nondegenerate data of a connected group

This module states the connected case of `NondegenerateLimitTemperedStatement` and the
reduction of that statement to it:

* `ConnectedNondegenerateLimitTemperedStatement`: for a connected linear real reductive group
  `G`, a Hilbert representation `δ` of `G` that is a limit of discrete series
  (`IsLimitOfDiscreteSeries 𝔥 λ Δ`) with nondegenerate data (`IsNondegenerateParameter`) and is
  unitary in its given inner product is tempered (`IsTempered`) for every Haar measure on the
  norm-one group `⁰G` (Knapp 1986, Theorem 12.26 (a), (b), printed p. 460, and
  Corollary 12.27, printed p. 461; Wallach 1988, Theorem 3.4.11, printed pp. 85–86);
* `NondegenerateLimitTemperedReductionStatement`: the connected case implies
  `NondegenerateLimitTemperedStatement`.
-/

set_option autoImplicit false

namespace Langlands.RealReductive

open MeasureTheory

universe u v w

/-- **Unitary limits of discrete series with nondegenerate data of a connected group are
tempered.** Let `G` be a connected linear real reductive group, `μ` a Haar measure on its
norm-one group `R.zeroGroup`, `𝔥` a Lie subalgebra, `λ` a form and `Δ` a set of forms on `𝔥`.
If a Hilbert representation `δ` of `G` is a limit of discrete series of data `(𝔥, λ, Δ)`
(`IsLimitOfDiscreteSeries`; in particular `𝔥` is a compact Cartan subalgebra), the data are
nondegenerate (`IsNondegenerateParameter`: `⟨λ, α⟩ ≠ 0` for every simple compact root `α` of
`Δ`) and `δ` is unitary in its given inner product (`IsUnitary`), then `δ` is tempered for `μ`
(`IsTempered`).

Knapp 1986, Theorem 12.26 (a), (b), printed p. 460, and Corollary 12.27, printed p. 461: the
limit of discrete series with nondegenerate data has an irreducible Harish-Chandra module, and
it is an irreducible tempered unitary representation up to infinitesimal equivalence.
Wallach 1988, Theorem 3.4.11, printed pp. 85–86: infinitesimally equivalent irreducible
unitary representations are unitarily equivalent. -/
def ConnectedNondegenerateLimitTemperedStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [ConnectedSpace G] (R : RealReductiveGroup 𝔸 G)
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    (μ : Measure R.zeroGroup) [Measure.IsHaarMeasure μ]
    (𝔥 : LieSubalgebra ℝ R.lieAlgebra) (lam : 𝔥 →ₗ[ℝ] ℂ) (Δ : Set (𝔥 →ₗ[ℝ] ℂ))
    (δ : HilbertRepresentation.{v, w} G),
    R.IsLimitOfDiscreteSeries 𝔥 lam Δ δ → R.IsNondegenerateParameter 𝔥 lam Δ →
      δ.IsUnitary → IsTempered R δ μ

/-- **Reduction to the connected case**: `ConnectedNondegenerateLimitTemperedStatement`
implies `NondegenerateLimitTemperedStatement`. -/
def NondegenerateLimitTemperedReductionStatement : Prop :=
  ConnectedNondegenerateLimitTemperedStatement.{u, v, w} →
    NondegenerateLimitTemperedStatement.{u, v, w}

end Langlands.RealReductive
