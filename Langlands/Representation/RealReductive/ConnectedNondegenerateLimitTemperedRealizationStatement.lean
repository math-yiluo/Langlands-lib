import Langlands.Representation.RealReductive.ConnectedNondegenerateLimitTemperedStatement
import Langlands.Representation.RealReductive.HarishChandraModuleExistsProof
import Langlands.Representation.RealReductive.StandardModules.GrothendieckGroup

/-!
# Tempered unitary realizations of limits of discrete series with nondegenerate data

For a connected linear real reductive group `G`, this module states

* `ConnectedNondegenerateLimitTemperedRealizationStatement`: the Harish-Chandra module of a
  limit of discrete series with nondegenerate data (`IsLimitOfDiscreteSeries`,
  `IsNondegenerateParameter`) is isomorphic to the Harish-Chandra module of an irreducible
  unitary Hilbert representation that is tempered (`IsTempered`) (Knapp 1986, Theorem 12.26 (a),
  (b), printed p. 460, and Corollary 12.27, printed p. 461, with "tempered" in the sense of
  Theorem 8.53, printed p. 260);
* `ConnectedNondegenerateLimitTemperedRealizationReductionStatement`: that statement implies
  `ConnectedNondegenerateLimitTemperedStatement` (through Wallach 1988, Theorem 3.4.11, printed
  pp. 85–86).

The module proves neither.
-/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive

open MeasureTheory

universe u v w

/-- **Limits of discrete series with nondegenerate data are infinitesimally equivalent to
irreducible tempered unitary representations** (Knapp 1986, §XII.7, Theorem 12.26 (a), (b),
printed p. 460, and Corollary 12.27, printed p. 461). Let `G` be a connected linear real
reductive group, `μ` a Haar measure on `⁰G = R.zeroGroup`, and `δ` a Hilbert representation of
`G` that is a limit of discrete series of data `(𝔥, λ, Δ)` (`IsLimitOfDiscreteSeries`) with
nondegenerate data (`IsNondegenerateParameter`). Then there is a Hilbert representation `δ₀` of
`G`, irreducible, unitary and tempered for `μ` (`IsTempered`), such that the Harish-Chandra
modules of `δ` and `δ₀` (the smooth `K`-finite vectors with their canonical actions of `K` and
of `𝔤_ℂ`) are isomorphic (`GKModule.IsEquivalent`). `δ` itself need not be unitary. -/
def ConnectedNondegenerateLimitTemperedRealizationStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [ConnectedSpace G] (R : RealReductiveGroup 𝔸 G)
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    (μ : Measure R.zeroGroup) [Measure.IsHaarMeasure μ]
    (𝔥 : LieSubalgebra ℝ R.lieAlgebra) (lam : 𝔥 →ₗ[ℝ] ℂ) (Δ : Set (𝔥 →ₗ[ℝ] ℂ))
    (δ : HilbertRepresentation.{v, w} G),
    R.IsLimitOfDiscreteSeries 𝔥 lam Δ δ → R.IsNondegenerateParameter 𝔥 lam Δ →
      ∃ δ₀ : HilbertRepresentation.{v, w} G,
        δ₀.IsIrreducible ∧ δ₀.IsUnitary ∧ IsTempered R δ₀ μ ∧
          (GKModule.ofRepresentation δ.toFrechet (harishChandraKAction R δ.toFrechet)
              (harishChandraLieAction R δ.toFrechet)
              (isHarishChandraModuleOf_harishChandra R δ.toFrechet)).IsEquivalent
            (GKModule.ofRepresentation δ₀.toFrechet (harishChandraKAction R δ₀.toFrechet)
              (harishChandraLieAction R δ₀.toFrechet)
              (isHarishChandraModuleOf_harishChandra R δ₀.toFrechet))

/-- **Reduction of the connected case to tempered realizations**:
`ConnectedNondegenerateLimitTemperedRealizationStatement` implies
`ConnectedNondegenerateLimitTemperedStatement`. A unitary `δ` and the irreducible unitary
tempered `δ₀` have isomorphic Harish-Chandra modules, so they are unitarily equivalent
(Wallach 1988, Theorem 3.4.11, printed pp. 85–86), and temperedness passes from `δ₀` to `δ`. -/
def ConnectedNondegenerateLimitTemperedRealizationReductionStatement : Prop :=
  ConnectedNondegenerateLimitTemperedRealizationStatement.{u, v, w} →
    ConnectedNondegenerateLimitTemperedStatement.{u, v, w}

end Langlands.RealReductive
