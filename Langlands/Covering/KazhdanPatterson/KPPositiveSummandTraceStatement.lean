import Langlands.Covering.KazhdanPatterson.KPDiscreteArchimedeanFactorStatement
import Langlands.Representation.Archimedean.HarishChandraIntegratedSmoothVectors
import Langlands.Analysis.OperatorTraceIsometry
noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter _root_.MeasureTheory Langlands.Global Langlands.Analysis _root_.Topology
open Langlands.TraceFormula.IsotypicTrace
open NormalizedTwoCocycle.Extension (projection)
open scoped _root_.InnerProductSpace Classical

attribute [local instance] trivialCoefficientAction

open Langlands.UnitaryOccurrence Langlands.Analysis.OperatorIdeals Langlands.Archimedean
open scoped ContDiff Manifold

set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxHeartbeats 1600000 in
/-- On an irreducible adelic summand a single nonzero equivariant operator
suffices to detect trace class of each positive archimedean test on a factor. -/
def KPPositiveSummandTraceStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n r : ℕ) [NeZero n] (A : Type) [CommGroup A]
    [Finite A] (D : RestrictedProductCocycleData (adelicTameLinearLevel
      (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces (K := K) n) r) A)
    (σ : RationalGL K r →* D.cocycle.Extension)
    [∀ v, TopologicalSpace (D.localCocycle v).Extension]
    [∀ v, IsTopologicalGroup (D.localCocycle v).Extension],
    r ≠ 0 → (∀ a : A, a ^ n = 1) →
    (∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ) →
    (∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension)) →
    (∀ v, IsLocalHomeomorph (projection (D.localCocycle v))) →
    ∀ (ν : Measure (KPAutomorphicQuotient D σ)) (hν : IsKPQuotientRightInvariant D σ ν)
      [IsFiniteMeasure ν] (X : Submodule ℂ (Lp ℂ 2 ν))
      (hX : IsIrreducibleSubrepresentation (kpL2RightAction ν hν) X),
    let R := restrictAction (kpL2RightOperator ν hν) X hX.2.2.1
    let B := D.coverMap.comp (D.restrictIn (kpArchimedeanPlaces K)ᶜ)
    let π := R.comp B
    let H := R.comp (kpPureArchimedeanSubgroup D).subtype
    letI : CompleteSpace X := hX.1.completeSpace_coe
    ∀ (W : Submodule ℂ X) (hW : IsIrreducibleInvariantSubspace H W),
    letI : CompleteSpace W := hW.2.1.completeSpace_coe
    letI := D.adelicTopology
    let G := kpPureArchimedeanSubgroup D
    let τ := restrictAction H W hW.2.2.1
    (∀ g x y, ⟪τ g x, τ g y⟫_ℂ = ⟪x, y⟫_ℂ) ∧ IsTopologicallyIrreducible τ ∧
    ∃ (hH : IsContinuousRepresentation H) (hτ : IsContinuousRepresentation τ),
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (M : Type) [TopologicalSpace M] (J : ModelWithCorners ℝ E M)
      [ChartedSpace M G] [MeasurableSpace G] [BorelSpace G]
      (μ : Measure G) [IsFiniteMeasureOnCompacts μ] (t : ManifoldTestFunction J G),
    let L : X →L[ℂ] X := integratedManifoldTestAction (V := X) J H hH μ t
    let Y : W →L[ℂ] W := integratedManifoldTestAction (V := W) J τ hτ μ t
    let P : X →L[ℂ] X := ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := X) (F := X) L ∘L L
    let Q : W →L[ℂ] W := ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := W) (F := W) Y ∘L Y
    (∀ b, Commute P (π b)) ∧ P ∘L W.subtypeL = W.subtypeL ∘L Q ∧
      ((∃ Z : X →L[ℂ] X, Z ≠ 0 ∧ (∀ g, Commute Z (H g)) ∧ IsTraceClass (E := X) (Z ∘L P)) →
        IsTraceClass (E := W) Q)

end Langlands.KazhdanPatterson
