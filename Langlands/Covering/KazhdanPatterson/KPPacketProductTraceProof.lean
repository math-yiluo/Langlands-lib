import Langlands.Covering.KazhdanPatterson.KPPacketProductTraceStatement
import Langlands.Covering.KazhdanPatterson.KPCommonSphericalModelsProof
import Langlands.Covering.KazhdanPatterson.KPSummandProductTraceProof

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

private theorem uniform_finset {I : Type} {p : I → Prop} (hp : ∀ᶠ i in cofinite, p i) :
    ∃ S : Finset I, ∀ i ∉ S, p i := by
  have h : {i | ¬ p i}.Finite := hp
  exact ⟨h.toFinset, fun i hi => not_not.mp fun hn => hi (h.mem_toFinset.mpr hn)⟩

attribute [local irreducible] IsTraceClass leftModulus operatorTrace

set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxHeartbeats 5000000 in
/-- Factor the tested trace for a genuine summand sharing the outside models,
with the places chosen uniformly from the initial summand. -/
theorem kpPacketProductTrace : KPPacketProductTraceStatement := by
  intro K _ _ n _ hζ m c hc ρ J hJ s hs hcoeff hTor _ _ A hOpen hproj ν hν hf ε hε V hV common
  obtain ⟨S₀, hgood⟩ := uniform_finset (kpCommonSphericalModels K n hζ m c hc ρ J hJ s hs hcoeff
    hTor hOpen hproj ν hν hf ε hε V hV)
  refine ⟨S₀, ?_⟩
  intro S hS X hX hcommon R π H
  obtain ⟨W, hW, -, hlevel⟩ := kpGenuineArchimedeanFactor K n hζ m c hc ρ J hJ s hs hcoeff hTor
    hOpen hproj ν hν hf ε hε X hX
  refine ⟨W, hW, ?_⟩
  intro G B he
  let : ∀ v, TopologicalSpace (G v) := fun v => (B v).topology
  have : ∀ v, IsTopologicalGroup (G v) := fun v => (B v).isTopologicalGroup
  have : ∀ v, T2Space (G v) := fun v => (B v).t2Space
  have : ∀ v, LocallyCompactSpace (G v) := fun v => (B v).locallyCompactSpace
  have : ∀ v, TotallyDisconnectedSpace (G v) := fun v => by
    let F := (HeightOneSpectrum.adicAbv K v.1).Completion
    have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (m + 1)
    exact (B v).totallyDisconnectedSpace
  let : ∀ v, MeasurableSpace (G v) := fun _ => borel _
  have : ∀ v, BorelSpace (G v) := fun _ => ⟨rfl⟩
  have : ∀ v, SecondCountableTopology (G v) := fun v =>
    localSplit_secondCountableTopology (kpFinitePlaceTwistedCocycle hζ v.1 c hc ρ) (B v)
  intro μ _ U _ _ τ ha hτ v e ι P
  let w : S ↪ KTheory.NumberFieldPlace K := ⟨v, Sum.inl_injective.comp Subtype.val_injective⟩
  have hw (p : S) : w p ∉ kpArchimedeanPlaces K := by
    rintro ⟨q, hq⟩
    cases hq
  have hec (p : S) : Continuous (e p) :=
    (e p).symm.toEquiv.continuous_symm_iff.mpr (he p).isOpenMap
  have hi (p : S) : IsKPL2RightTranslationIsotypic ν hν (τ p)
      ((A.localEmbedding (w p)).comp (e p).toMonoidHom) X := by
    have heq : kpFinitePlaceTwistedAdelicEmbedding hζ p.1 c hc ρ hJ s hs =
        (A.localEmbedding (w p)).comp (e p).toMonoidHom := by
      ext1 x
      exact kpFactorApply (WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ p.1 c hc ρ hJ s hs)
        (kpFinitePlaceTwistedCoverEquiv hζ p.1 c hc ρ) (A.localEmbedding (w p))
        (WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ p.1 c hc ρ hJ s hs)
        (kpFinitePlaceAdelicEmbedding_apply hζ c hc ρ hJ s hs p.1) x
    rw [← heq]
    exact (hτ p).1
  let σ := WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor
  let : IsFiniteMeasure ν := hf
  refine kpSummandProductTrace K n (m + 1) (rootsOfUnity n K) A σ (Nat.succ_ne_zero _)
    (fun a => Subtype.ext a.property)
    (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)
    hOpen hproj ν hν X hX.2 W hW hlevel S w hw ?_ G μ e hec U τ ha (fun p => ⟨(hτ p).2, hi p⟩)
  rintro (p | p) hp hp'
  · have hn : p ∉ S := fun h => hp ⟨⟨p, h⟩, rfl⟩
    exact hgood p (mt (@hS p) hn) X (hcommon p hn)
  · exact (hp' ⟨p, rfl⟩).elim

end Langlands.KazhdanPatterson
