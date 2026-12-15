import Langlands.Covering.KazhdanPatterson.KPOrdinaryFibreStatement
import Langlands.Covering.KazhdanPatterson.KPDiscreteManifoldMomentReductionStatement

noncomputable section
set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open MeasureTheory Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.Archimedean
open Langlands.Global Langlands.Automorphic Langlands.Unramified RankTwoMoments
open scoped _root_.InnerProductSpace ContDiff Manifold Classical

/-- A positive trace function on the archimedean test space. -/
def KPManifoldTraceFactor {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type} [TopologicalSpace M] (J : ModelWithCorners ℝ E M)
    {G : Type} [Group G] [TopologicalSpace G] [ChartedSpace M G] [MeasurableSpace G]
    [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] (q : ManifoldTestFunction J G → ℂ) : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
    (σ : G →* (H →L[ℂ] H)) (hc : IsContinuousRepresentation σ),
    (∀ g x y, ⟪σ g x, σ g y⟫_ℂ = ⟪x, y⟫_ℂ) ∧ IsTopologicallyIrreducible σ ∧
    ∀ t, let A := integratedManifoldTestAction J σ hc μ t
         IsTraceClass (A.adjoint ∘L A) ∧ q t = operatorTrace (A.adjoint ∘L A)

/-- Compare labelled positive traces from two discrete word expansions and
an integral remainder. The ordinary weight is specified only in aggregate. -/
def KPDiscreteWordComparisonStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]
    (V : Finset (FinitePlace K)),
  let W := {v // v ∉ V}
  ∀ (_w₀ : W) (I O A F : Type) (z : I → W → Pair) (x : O → W → Pair) (y : W → Pair),
    (∀ w, Hermitian (y w)) →
    (∀ j, ∃ D : IsobaricData K, KPHasIsobaricParameters (V := V) D
      (fun w => Eigenvalues.ofTuple (x j w))) →
  let s := {j | ∀ w, RankTwoMoments.trace (x j w) = RankTwoMoments.trace (y w) ∧
    det (x j w) = det (y w)}
  let L := {D : IsobaricData K // ∃ j : s, KPHasIsobaricParameters (V := V) D
    (fun w => Eigenvalues.ofTuple (x j.val w))}
  ∀ (i : A → I) (p : F → A → ℂ) (q : F → L → ℂ)
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (M : Type) [TopologicalSpace M] (J : ModelWithCorners ℝ E M)
    (G : Type) [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace M G] [LieGroup J ∞ G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure]
    (P : A → ManifoldTestFunction J G → ℂ) (Q : L → ManifoldTestFunction J G → ℂ),
    (∀ a, KPManifoldTraceFactor J μ (P a)) → (∀ l, KPManifoldTraceFactor J μ (Q l)) →
  ∀ (d : A → ℝ) (e : L → ℝ) (u : L → ℂ), (∀ l, ‖u l‖ = 1) →
    (∀ (r : ℝ) (f : F) (t : ManifoldTestFunction J G),
      ∃ (a : I → ℂ) (b : O → ℂ) (T U : List (W × ℕ × ℤ) → ℂ),
        KPDiscreteWordSum z a T ∧ KPDiscreteWordSum x b U ∧ LineTrace (fun l => T l - U l) ∧
        KPDiscreteWordFibre z a y i ∧ (∀ j, a (i j) = if d j = r then p f j * P j t else 0) ∧
        ∀ l, (∑' j : s, b j.val) = if e l = r then u l * q f l * Q l t else 0) →
    KPCommonLinearSpectrum K L ∧ KPDiscreteSquareComparison W A L F
      (fun f => Sum.elim (p f) (q f))

end Langlands.KazhdanPatterson
