import Langlands.Representation.RealReductive.CoefficientAsymptoticsStatement
import Langlands.Representation.RealReductive.ConnectedNondegenerateLimitTemperedRealizationStatement
import Langlands.Representation.RealReductive.InducedRepresentation
import Langlands.Representation.RealReductive.SingularTranslationFromPrimaryRoundTrips

/-! # From limits of discrete series to imaginary induction -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive

open MeasureTheory Langlands.Archimedean

universe u v w

/-- The nonzero irreducible case of Knapp, Theorem 12.26(a),(b), on the translated module. -/
def ConnectedNondegenerateLimitIrreducibleStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [ConnectedSpace G] (R : RealReductiveGroup 𝔸 G)
    (𝔥 : LieSubalgebra ℝ R.lieAlgebra) (lam : 𝔥 →ₗ[ℝ] ℂ) (Δ : Set (𝔥 →ₗ[ℝ] ℂ))
    (δ : HilbertRepresentation.{v, w} G),
    R.IsLimitOfDiscreteSeries 𝔥 lam Δ δ → R.IsNondegenerateParameter 𝔥 lam Δ →
      (GKModule.ofHilbertRepresentation R δ).IsIrreducible

/-- The coefficient condition of Knapp, Theorem 8.53(a), with a continuous
functional on the left and compact finiteness imposed on the coefficient itself. -/
def HasTemperedBifiniteCoefficients {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸]
    [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G) (π : HilbertRepresentation.{v, w} G)
    [MeasurableSpace R.zeroGroup] (μ : Measure R.zeroGroup) : Prop :=
  ∀ x ∈ kFiniteVectors (linearRepresentation π.action) R.maximalCompact,
    ∀ ℓ : π.Space →L[ℂ] ℂ, IsKBifiniteFunction R (fun g => ℓ (π.action g x)) →
      ∀ p : ℝ, 2 < p → MemLp (fun g : R.zeroGroup => ℓ (π.action (g : G) x)) (ENNReal.ofReal p) μ

/-- Temperedness of the coefficients of an irreducible limit, from Knapp,
Theorems 12.26(a) and 12.23. The Hilbert norm may be arbitrary. -/
def ConnectedIrreducibleLimitCoefficientsStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [ConnectedSpace G] (R : RealReductiveGroup 𝔸 G)
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    (μ : Measure R.zeroGroup) [Measure.IsHaarMeasure μ]
    (𝔥 : LieSubalgebra ℝ R.lieAlgebra) (lam : 𝔥 →ₗ[ℝ] ℂ) (Δ : Set (𝔥 →ₗ[ℝ] ℂ))
    (δ : HilbertRepresentation.{v, w} G),
    R.IsLimitOfDiscreteSeries 𝔥 lam Δ δ → δ.IsIrreducible →
      HasTemperedBifiniteCoefficients R δ μ

/-- Knapp, Theorem 8.53(a) implies (c), in the form of a nonzero morphism
into the Harish-Chandra module of a normalized induction. -/
def ConnectedBifiniteDiscreteSeriesInductionStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [ConnectedSpace G] (R : RealReductiveGroup 𝔸 G)
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    (μ : Measure R.zeroGroup) [Measure.IsHaarMeasure μ]
    (π : HilbertRepresentation.{v, w} G),
    R.zeroGroup = ⊤ → IsAdmissibleLC π.action R.maximalCompact → π.IsIrreducible →
    HasTemperedBifiniteCoefficients R π μ →
      ∃ (P : ParabolicPair R) (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup)
        (ν : P.ComplexDual), P.zeroLevi.IsIrreducibleDiscreteSeries σ ∧
          (∀ H : P.splitPart, (ν H).re = 0) ∧
          let X := GKModule.ofHilbertRepresentation R π
          let Y := GKModule.ofHilbertRepresentation R (P.normalizedInduction σ ν)
          ∃ T : X.Space →ₗ[ℂ] Y.Space, T ≠ 0 ∧ X.IsIntertwiner Y T

/-- These three inputs suffice for the irreducible tempered unitary realization
of each limit with nondegenerate data (Knapp, Corollary 12.27). -/
def ConnectedLimitInductionReductionStatement : Prop :=
  ConnectedNondegenerateLimitIrreducibleStatement.{u, v, w} →
  ConnectedIrreducibleLimitCoefficientsStatement.{u, v, w} →
  ConnectedBifiniteDiscreteSeriesInductionStatement.{u, v, w} →
  ConnectedNondegenerateLimitTemperedRealizationStatement.{u, v, w}

end Langlands.RealReductive
