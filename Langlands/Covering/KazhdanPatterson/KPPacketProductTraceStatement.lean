import Langlands.Covering.KazhdanPatterson.KPSummandProductTraceStatement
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
open Langlands.Analysis.OperatorIdeals

set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxHeartbeats 3500000 in
/-- The factorized trace for any discrete summand sharing the original
outside components, uniformly in sufficiently large finite test sets. -/
def KPPacketProductTraceStatement : Prop :=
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
  ∀ (X : Submodule ℂ (Lp ℂ 2 ν)) (hX : IsKPDiscreteAutomorphicRepresentation ν hν ε X),
    (∀ v ∉ S, common v X) →
    let R := restrictAction (kpL2RightOperator ν hν) X hX.2.2.2.1
    let π := R.comp (A.coverMap.comp (A.restrictIn (kpArchimedeanPlaces K)ᶜ))
    let H := R.comp (kpPureArchimedeanSubgroup A).subtype
    letI : CompleteSpace X := hX.2.1.completeSpace_coe
    ∃ (W : Submodule ℂ X) (hW : IsIrreducibleInvariantSubspace H W),
    letI : CompleteSpace W := hW.2.1.completeSpace_coe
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
  ∀ (μ : ∀ v, Measure (G v)) [∀ v, (μ v).IsHaarMeasure]
    (U : S → Type) [∀ p, AddCommGroup (U p)] [∀ p, Module ℂ (U p)]
    (τ : ∀ p, Representation ℂ (G p) (U p)) (ha : ∀ p, IsAdmissible (τ p)),
    (∀ p, IsKPL2RightTranslationIsotypic ν hν (τ p)
      (kpFinitePlaceTwistedAdelicEmbedding hζ p.1 c hc ρ hJ s hs) X ∧ (τ p).IsIrreducible) →
    let v := fun p : S => (Sum.inl p.1 : KTheory.NumberFieldPlace K)
    let e := fun p : S => ((WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ p.1 c hc ρ hJ s hs).trans
        (kpFinitePlaceTwistedCoverEquiv hζ p.1 c hc ρ).symm).symm
    let ι := fun p => (RestrictedProduct.mulSingleMonoidHom A.liftedLevel (v p)).comp (e p).toMonoidHom
    let P := (fixedSpace π (kpOutsideLevel A.liftedLevel (Set.range v))).starProjection
    ∃ (hn : ∀ b x, ‖π b x‖ = ‖x‖) (hc : ∀ p x, Continuous fun g => π (ι p g) x),
    P ≠ 0 ∧ ∀ (L : X →L[ℂ] X) (Y : W →L[ℂ] W), (∀ b, Commute L (π b)) →
      L ∘L W.subtypeL = W.subtypeL ∘L Y → IsTraceClass (E := W) Y →
    ∀ f : ∀ p, SchwartzBruhat (G p),
    let Z := localProd μ π ι hn hc (fun p => (ha p).1) (Finset.univ : Finset S).toList
      (fun p => Hecke.integratedAction (μ p) (τ p) (ha p).1 (f p)) ∘L (L ∘L P)
    IsTraceClass (E := X) Z ∧ operatorTrace (E := X) Z =
      (∏ p, Character.distribution (μ p) (τ p) (ha p) (f p)) * operatorTrace (E := W) Y

end Langlands.KazhdanPatterson
