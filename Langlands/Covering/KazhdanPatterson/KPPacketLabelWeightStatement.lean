import Langlands.Covering.KazhdanPatterson.KPOutsideLevelCompressionStatement
import Langlands.Covering.KazhdanPatterson.KPDiscreteLabelSpace
import Langlands.Representation.Archimedean.HarishChandraIntegratedSmoothVectors
import Langlands.TraceFormula.RestrictedTensor.Trace
import Langlands.Covering.KazhdanPatterson.LocalSplitSecondCountable
import Langlands.Covering.KazhdanPatterson.KPGlobalLiftStatement

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter _root_.MeasureTheory Langlands.Global NumberField
open IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
open scoped Classical

open Langlands.Analysis Langlands.TraceFormula.IsotypicTrace
open Langlands.UnitaryOccurrence Langlands.HarmonicAnalysis Langlands.TraceFormula.RestrictedTensor
open Langlands.Analysis.OperatorIdeals Langlands.Archimedean
open scoped _root_.InnerProductSpace ContDiff Manifold

set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxHeartbeats 6000000 in
/-- The weight of a positive manifold test times finite local tests on the
part of the genuine spectrum selected by a real label. -/
def KPPacketLabelWeightStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty) (r' : ℕ) (c : ℤ)
    (hc : ∀ v : KTheory.NumberFieldPlace K,
      (typeASteinbergProjection (r' + 1) (placeCompletion K v)).ker ≤
        Subgroup.center (TypeASteinbergGroup (r' + 1) (placeCompletion K v)))
    (ρ : ∀ v : KTheory.NumberFieldPlace K,
      (typeASteinbergProjection (r' + 1) (placeCompletion K v)).ker →* rootsOfUnity n K)
    (J : ∀ v : KTheory.NumberFieldPlace K,
      Subgroup (Matrix.SpecialLinearGroup (Fin (r' + 1 + 1)) (placeCompletion K v)))
    (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
      J v = integralSpecialLinear (r' + 1 + 1) (kpNumberFieldIntegralRings v))
    (s : ∀ v : KTheory.NumberFieldPlace K,
      J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
    (hs : ∀ v (x : J v), (s v x).right = x.val)
    (hcoeff : ∀ v : KTheory.NumberFieldPlace K, ∀ (α : TypeARoot (r' + 1 + 1))
      (a b : (placeCompletion K v)ˣ),
      ρ v (typeASteinbergDefect α a b) =
        (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹)
    (hTor : Function.Injective (typeATorusQuotientProjection (r' + 1) K))
    [∀ v, TopologicalSpace
      ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle
        v).Extension]
    [∀ v, IsTopologicalGroup
      ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle
        v).Extension],
  let A := WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs
  (∀ᶠ v in cofinite, IsOpen (A.liftedLevel v : Set (A.localCocycle v).Extension)) →
  (∀ v, IsLocalHomeomorph (projection (A.localCocycle v))) →
  ∀ (ν : Measure (KPAutomorphicQuotient A
      (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor)))
    (hν : IsKPQuotientRightInvariant A _ ν), IsFiniteMeasure ν →
  ∀ (ε : rootsOfUnity n K →* ℂˣ), Function.Injective ε →
  ∀ V : Submodule ℂ (Lp ℂ 2 ν), IsKPDiscreteAutomorphicRepresentation ν hν ε V →
  let common := fun (v : HeightOneSpectrum (𝓞 K)) (X : Submodule ℂ (Lp ℂ 2 ν)) =>
      ∃ (Wt : Type) (_ : AddCommGroup Wt) (_ : Module ℂ Wt)
        (τt : Representation ℂ (kpFinitePlaceTwistedCocycle hζ v c hc ρ).Extension Wt)
        (Dv : LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v c hc ρ))),
        @IsHomeomorph _ _ _ Dv.topology
          ((WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs).trans
            (kpFinitePlaceTwistedCoverEquiv hζ v c hc ρ).symm) ∧
        τt.IsIrreducible ∧ (letI := Dv.topology; IsAdmissible τt) ∧
        IsKPL2RightTranslationIsotypic ν hν τt
          (kpFinitePlaceTwistedAdelicEmbedding hζ v c hc ρ hJ s hs) V ∧
        IsKPL2RightTranslationIsotypic ν hν τt
          (kpFinitePlaceTwistedAdelicEmbedding hζ v c hc ρ hJ s hs) X
  ∃ S₀ : Finset (HeightOneSpectrum (𝓞 K)),
  ∀ S : Finset (HeightOneSpectrum (𝓞 K)), S₀ ⊆ S →
  let G := fun v : S => (kpFinitePlaceTwistedCocycle hζ v.1 c hc ρ).Extension
  ∀ B : ∀ v : S, LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v.1 c hc ρ)),
    (∀ v : S, @IsHomeomorph _ _ _ (B v).topology
      ((WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v.1 c hc ρ hJ s hs).trans
        (kpFinitePlaceTwistedCoverEquiv hζ v.1 c hc ρ).symm)) →
  letI : ∀ v, TopologicalSpace (G v) := fun v => (B v).topology
  haveI : ∀ v, IsTopologicalGroup (G v) := fun v => (B v).isTopologicalGroup
  haveI : ∀ v, T2Space (G v) := fun v => (B v).t2Space
  haveI : ∀ v, LocallyCompactSpace (G v) := fun v => (B v).locallyCompactSpace
  haveI : ∀ v, TotallyDisconnectedSpace (G v) := fun v => by
    let F := (HeightOneSpectrum.adicAbv K v.1).Completion
    have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (r' + 1)
    exact (B v).totallyDisconnectedSpace
  letI : ∀ v, MeasurableSpace (G v) := fun _ => borel _
  haveI : ∀ v, BorelSpace (G v) := fun _ => ⟨rfl⟩
  haveI : ∀ v, SecondCountableTopology (G v) := fun v =>
    localSplit_secondCountableTopology (kpFinitePlaceTwistedCocycle hζ v.1 c hc ρ) (B v)
  ∀ (μ : ∀ v, Measure (G v)) [∀ v, (μ v).IsHaarMeasure],
    let v := fun p : S => (Sum.inl p.1 : KTheory.NumberFieldPlace K)
    let e := fun p : S => ((WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ p.1 c hc ρ hJ s hs).trans
        (kpFinitePlaceTwistedCoverEquiv hζ p.1 c hc ρ).symm).symm
    let ι := fun p => (RestrictedProduct.mulSingleMonoidHom A.liftedLevel (v p)).comp (e p).toMonoidHom
    let b := A.coverMap.comp (A.restrictIn (kpArchimedeanPlaces K)ᶜ)
    let Γ := kpPureArchimedeanSubgroup A
    letI := A.adelicTopology
    ∀ (C : Set (Submodule ℂ (Lp ℂ 2 ν))) (d : Submodule ℂ (Lp ℂ 2 ν) → ℝ),
    (∀ X ∈ C, IsIrreducibleSubrepresentation (kpL2RightAction ν hν) X) →
    C.Pairwise (fun X Y => X ⟂ Y) →
    let F := kpLabelSpace hν ε C d
    let π := fun a => (kpLabelAction hν ε C d a).comp b
    let H' := fun a => (kpLabelAction hν ε C d a).comp Γ.subtype
    let P := fun a => (fixedSpace (π a) (kpOutsideLevel A.liftedLevel (Set.range v))).starProjection
    ∃ (hn : ∀ a g x, ‖π a g x‖ = ‖x‖) (hc' : ∀ a p x, Continuous fun g => π a (ι p g) x)
      (hH' : ∀ a, IsContinuousRepresentation (H' a)),
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (M : Type) [TopologicalSpace M] (J₀ : ModelWithCorners ℝ E M)
      [ChartedSpace M Γ] [MeasurableSpace Γ] [BorelSpace Γ]
      (μ₀ : Measure Γ) [IsFiniteMeasureOnCompacts μ₀],
    let T := fun a (t : ManifoldTestFunction J₀ Γ) (f : ∀ p, SchwartzBruhat (G p)) =>
      let L := integratedManifoldTestAction (V := F a) J₀ (H' a) (hH' a) μ₀ t
      let N := ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := F a) (F := F a) L ∘L L
      ((Finset.univ : Finset S).toList.map fun p =>
        heckeOperator (μ p) (π a) (ι p) (hn a) (hc' a p) (f p)).prod ∘L (N ∘L P a)
    (∀ a t f, IsTraceClass (E := F a) (T a t f)) →
  ∀ (X : Submodule ℂ (Lp ℂ 2 ν)) (hX : IsKPDiscreteAutomorphicRepresentation ν hν ε X),
    X ∈ C → (∀ v ∉ S, common v X) →
    let R := restrictAction (kpL2RightOperator ν hν) X hX.2.2.2.1
    let H := R.comp (kpPureArchimedeanSubgroup A).subtype
    letI : CompleteSpace X := hX.2.1.completeSpace_coe
    ∃ (W : Submodule ℂ X) (hW : IsIrreducibleInvariantSubspace H W),
    letI : CompleteSpace W := hW.2.1.completeSpace_coe
    let η := restrictAction H W hW.2.2.1
    (∀ g x y, ⟪η g x, η g y⟫_ℂ = ⟪x, y⟫_ℂ) ∧ IsTopologicallyIrreducible η ∧
    ∃ hη : IsContinuousRepresentation η,
    ∀ (U : S → Type) [∀ p, AddCommGroup (U p)] [∀ p, Module ℂ (U p)]
    (τ : ∀ p, Representation ℂ (G p) (U p)) (ha : ∀ p, IsAdmissible (τ p)),
    (∀ p, IsKPL2RightTranslationIsotypic ν hν (τ p)
      (kpFinitePlaceTwistedAdelicEmbedding hζ p.1 c hc ρ hJ s hs) X ∧ (τ p).IsIrreducible) →
    ∀ t : ManifoldTestFunction J₀ Γ,
    let Y := integratedManifoldTestAction (V := W) J₀ η hη μ₀ t
    let Q := ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := W) (F := W) Y ∘L Y
    IsTraceClass (E := W) Q ∧ ∀ a f,
      kpDiscreteTraceWeight C (kpLabelExtension hν ε C d a (T a t f)) X =
        if d X = a then
          (∏ p, Character.distribution (μ p) (τ p) (ha p) (f p)) * operatorTrace (E := W) Q
        else 0

end Langlands.KazhdanPatterson
