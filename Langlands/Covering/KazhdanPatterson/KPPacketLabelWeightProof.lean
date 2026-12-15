import Langlands.Covering.KazhdanPatterson.KPPacketLabelWeightStatement
import Langlands.Covering.KazhdanPatterson.KPCommonSphericalModelsProof
import Langlands.Covering.KazhdanPatterson.KPAmbientSummandTraceProof
import Langlands.TraceFormula.MultiPlace.UnitaryOccurrence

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

private theorem uniform_outside {I : Type} {p : I → Prop} (hp : ∀ᶠ i in cofinite, p i) :
    ∃ S : Finset I, ∀ i ∉ S, p i := by
  have h : {i | ¬ p i}.Finite := hp
  exact ⟨h.toFinset, fun i hi => not_not.mp fun hn => hi (h.mem_toFinset.mpr hn)⟩

attribute [local irreducible] IsTraceClass leftModulus operatorTrace

set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxHeartbeats 14000000 in
/-- Compute the labelled trace weight for a genuine summand sharing the outside models,
with the places chosen uniformly from the initial summand. -/
theorem kpPacketLabelWeight : KPPacketLabelWeightStatement := by
  intro K _ _ n _ hζ m c hc ρ J hJ s hs hcoeff hTor _ _ A hOpen hproj ν hν hf ε hε V hV common
  obtain ⟨S₀, hgood⟩ := uniform_outside (kpCommonSphericalModels K n hζ m c hc ρ J hJ s hs hcoeff
    hTor hOpen hproj ν hν hf ε hε V hV)
  refine ⟨S₀, ?_⟩
  intro S hS G B he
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
  intro μ _ v e ι b Γ C d hC ho F π H' P
  let := A.adelicTopology
  let : IsFiniteMeasure ν := hf
  let σ := WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor
  have hσ := WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor
  have hn : ∀ a g x, ‖π a g x‖ = ‖x‖ := fun a g => kpLabelAction_norm hν ε C d a (b g)
  have hcont := continuous_kpL2RightAction_orbit hν hσ hOpen hproj (Nat.succ_ne_zero _)
    (fun a => Subtype.ext a.property)
  let w : S ↪ KTheory.NumberFieldPlace K := ⟨v, Sum.inl_injective.comp Subtype.val_injective⟩
  have hw (p : S) : w p ∉ kpArchimedeanPlaces K := by
    rintro ⟨q, hq⟩
    cases hq
  have hec (p : S) : Continuous (e p) :=
    (e p).symm.toEquiv.continuous_symm_iff.mpr (he p).isOpenMap
  have hc' : ∀ a p x, Continuous fun g => π a (ι p g) x := fun a p x =>
    ((hcont x.val).comp ((A.continuous_coverMap.comp (A.continuous_restrictIn
      (kpArchimedeanPlaces K)ᶜ)).comp ((A.continuous_mulSingleMonoidHom (v p)).comp (hec p)))).subtype_mk _
  have hH' : ∀ a, IsContinuousRepresentation (H' a) := fun a =>
    Langlands.TraceFormula.MultiPlace.continuous_unitaryAction (H' a)
      (fun g => kpLabelAction_norm hν ε C d a g.val)
      (fun x => ((hcont x.val).comp continuous_subtype_val).subtype_mk _)
  refine ⟨hn, hc', hH', ?_⟩
  intro E _ _ M _ J₀ _ _ _ μ₀ _ T hT X hX hXC hcommon R H
  obtain ⟨W, hW, -, hlevel⟩ := kpGenuineArchimedeanFactor K n hζ m c hc ρ J hJ s hs hcoeff hTor
    hOpen hproj ν hν hf ε hε X hX
  let : CompleteSpace X := hX.2.1.completeSpace_coe
  let : CompleteSpace W := hW.2.1.completeSpace_coe
  obtain ⟨huη, hiη, hH, hη, -⟩ := kpPositiveSummandTrace K n (m + 1) (rootsOfUnity n K) A σ
    (Nat.succ_ne_zero _) (fun a => Subtype.ext a.property) hσ hOpen hproj ν hν X hX.2 W hW
  refine ⟨W, hW, huη, hiη, hη, ?_⟩
  intro U _ _ τ ha hτ t Y Q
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
  have hout : ∀ i ∉ Set.range w, i ∉ kpArchimedeanPlaces K →
      IsOpen (A.liftedLevel i : Set (A.localCocycle i).Extension) ∧
      IsCompact (A.liftedLevel i : Set (A.localCocycle i).Extension) ∧
      ∃ (U : Type) (_ : AddCommGroup U) (_ : Module ℂ U)
        (τ : Representation ℂ (A.localCocycle i).Extension U),
        IsAdmissible τ ∧ τ.IsIrreducible ∧ IsKPL2RightTranslationIsotypic ν hν τ (A.localEmbedding i) X ∧
        fixedVectors τ (A.liftedLevel i) ≠ ⊥ ∧ Module.finrank ℂ (fixedVectors τ (A.liftedLevel i)) ≤ 1 := by
    rintro (p | p) hp hp'
    · have hnot : p ∉ S := fun h => hp ⟨⟨p, h⟩, rfl⟩
      exact hgood p (mt (@hS p) hnot) X (hcommon p hnot)
    · exact (hp' ⟨p, rfl⟩).elim
  obtain ⟨-, -, _, _, hfactor⟩ := kpAmbientSummandTrace K n (m + 1) (rootsOfUnity n K) A σ
    (Nat.succ_ne_zero _) (fun a => Subtype.ext a.property) hσ hOpen hproj ν hν X hX.2 W hW
    hlevel S w hw hout G μ e hec U τ ha (fun p => ⟨(hτ p).2, hi p⟩)
  let a := d X
  let j := kpLabelInclusion hν ε d a hXC hX rfl
  let L := integratedManifoldTestAction (V := F a) J₀ (H' a) (hH' a) μ₀ t
  let N := ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := F a) (F := F a) L ∘L L
  have hu : ∀ g x y, ⟪H g x, H g y⟫_ℂ = ⟪x, y⟫_ℂ := fun g x y =>
    (kpL2RightTranslate ν hν g.val).inner_map_map x.val y.val
  have hN := PositiveOccurrence.positive (V := F a) (W := X) μ₀ (hH' a) hH
    (fun g => kpLabelAction_inner hν ε C d a g.val) hu j (fun _ _ => rfl) t
  obtain ⟨hQ, heq⟩ := hfactor (F a) (π a) (fun g => kpLabelAction_inner hν ε C d a (b g)) j
    (kpLabelInclusion_isometry hν ε d a hXC hX rfl) (fun _ _ => rfl) (hn a) (hc' a) E M J₀ μ₀ t N hN
    (hT a t)
  refine ⟨hQ, ?_⟩
  intro z f
  rw [kpDiscreteTraceWeight_label hν ε d z hC ho hXC hX]
  split
  next hz => subst z; exact heq f
  next => rfl

end Langlands.KazhdanPatterson
