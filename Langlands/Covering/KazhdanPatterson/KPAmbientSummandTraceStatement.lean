import Langlands.Covering.KazhdanPatterson.KPDiscreteArchimedeanFactorStatement
import Langlands.Covering.KazhdanPatterson.KPOutsideLevelCompressionStatement
import Langlands.TraceFormula.RestrictedTensor.Trace
import Langlands.Representation.Archimedean.HarishChandraIntegratedSmoothVectors
noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter _root_.MeasureTheory Langlands.Global Langlands.Analysis _root_.Topology
open Langlands.TraceFormula.IsotypicTrace
open NormalizedTwoCocycle.Extension (projection)
open scoped _root_.InnerProductSpace Classical

attribute [local instance] trivialCoefficientAction

open Langlands.UnitaryOccurrence Langlands.HarmonicAnalysis Langlands.TraceFormula.RestrictedTensor
open Langlands.Analysis.OperatorIdeals Langlands.Archimedean
open scoped ContDiff Manifold

set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxHeartbeats 3500000 in
/-- The trace of the level-projected compression of an ambient product with
a positive archimedean test on one discrete summand. -/
def KPAmbientSummandTraceStatement : Prop :=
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
    (∃ T : Finset (KTheory.NumberFieldPlace K), ∀ b ∈ D.levelFamiliesAway T,
        ∀ x ∈ W, R (D.coverMap b) x = x) →
    ∀ (S : Type) [Fintype S] [DecidableEq S] (v : S ↪ KTheory.NumberFieldPlace K),
    (∀ p, v p ∉ kpArchimedeanPlaces K) →
    (∀ i ∉ Set.range v, i ∉ kpArchimedeanPlaces K →
      IsOpen (D.liftedLevel i : Set (D.localCocycle i).Extension) ∧
      IsCompact (D.liftedLevel i : Set (D.localCocycle i).Extension) ∧
      ∃ (U : Type) (_ : AddCommGroup U) (_ : Module ℂ U)
        (τ : Representation ℂ (D.localCocycle i).Extension U),
        IsAdmissible τ ∧ τ.IsIrreducible ∧ IsKPL2RightTranslationIsotypic ν hν τ (D.localEmbedding i) X ∧
        fixedVectors τ (D.liftedLevel i) ≠ ⊥ ∧ Module.finrank ℂ (fixedVectors τ (D.liftedLevel i)) ≤ 1) →
    ∀ (G : S → Type) [∀ p, Group (G p)] [∀ p, TopologicalSpace (G p)]
      [∀ p, IsTopologicalGroup (G p)] [∀ p, T2Space (G p)] [∀ p, LocallyCompactSpace (G p)]
      [∀ p, TotallyDisconnectedSpace (G p)] [∀ p, SecondCountableTopology (G p)]
      [∀ p, MeasurableSpace (G p)] [∀ p, BorelSpace (G p)]
      (μ : ∀ p, Measure (G p)) [∀ p, (μ p).IsHaarMeasure]
      (e : ∀ p, G p ≃* (D.localCocycle (v p)).Extension), (∀ p, Continuous (e p)) →
    ∀ (U : S → Type) [∀ p, AddCommGroup (U p)] [∀ p, Module ℂ (U p)]
      (ρ : ∀ p, Representation ℂ (G p) (U p)) (ha : ∀ p, IsAdmissible (ρ p)),
    (∀ p, (ρ p).IsIrreducible ∧ IsKPL2RightTranslationIsotypic ν hν (ρ p)
      ((D.localEmbedding (v p)).comp (e p).toMonoidHom) X) →
    let ι := fun p => (RestrictedProduct.mulSingleMonoidHom D.liftedLevel (v p)).comp (e p).toMonoidHom
    letI := D.adelicTopology
    let τ := restrictAction H W hW.2.2.1
    let Γ := kpPureArchimedeanSubgroup D
    (∀ g x y, ⟪τ g x, τ g y⟫_ℂ = ⟪x, y⟫_ℂ) ∧ IsTopologicallyIrreducible τ ∧
    ∃ (hH : IsContinuousRepresentation H) (hτ : IsContinuousRepresentation τ),
    ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
      (π' : D.RestrictedLocalCovers →* (F →L[ℂ] F)),
      (∀ b x y, ⟪π' b x, π' b y⟫_ℂ = ⟪x, y⟫_ℂ) →
    ∀ (j : X →L[ℂ] F), j.adjoint ∘L j = 1 → (∀ b x, j (π b x) = π' b (j x)) →
    ∀ (hn : ∀ b x, ‖π' b x‖ = ‖x‖) (hc : ∀ p x, Continuous fun g => π' (ι p g) x)
      (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (M : Type) [TopologicalSpace M] (J : ModelWithCorners ℝ E M)
      [ChartedSpace M Γ] [MeasurableSpace Γ] [BorelSpace Γ]
      (μ₀ : Measure Γ) [IsFiniteMeasureOnCompacts μ₀] (t : ManifoldTestFunction J Γ),
    let L := integratedManifoldTestAction (V := X) J H hH μ₀ t
    let Y := integratedManifoldTestAction (V := W) J τ hτ μ₀ t
    let Q := ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := W) (F := W) Y ∘L Y
    ∀ L' : F →L[ℂ] F,
    L' ∘L j = j ∘L (ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := X) (F := X) L ∘L L) →
    let P' := (fixedSpace π' (kpOutsideLevel D.liftedLevel (Set.range v))).starProjection
    let T := fun (f : ∀ p, SchwartzBruhat (G p)) =>
      ((Finset.univ : Finset S).toList.map fun p =>
        heckeOperator (μ p) π' (ι p) hn (hc p) (f p)).prod ∘L (L' ∘L P')
    (∀ f, IsTraceClass (T f)) →
    IsTraceClass (E := W) Q ∧ ∀ f, operatorTrace (E := X) (j.adjoint ∘L T f ∘L j) =
      (∏ p, Character.distribution (μ p) (ρ p) (ha p) (f p)) * operatorTrace (E := W) Q

end Langlands.KazhdanPatterson
