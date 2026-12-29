import Batteries.Tactic.OpenPrivate
import Langlands.Covering.KazhdanPatterson.KPSelectedAdelicKernel
import Langlands.Covering.KazhdanPatterson.KPProjectedTrace
import Langlands.Covering.KazhdanPatterson.KPLabelConvolutionWordProof

/-! # Inserting the unramified operators in the full covering integral -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 8192

namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory Global KTheory GlobalClassFieldTheory.Reciprocity IsDedekindDomain
open NumberField hiding FinitePlace InfinitePlace
open Langlands.Analysis Langlands.TraceFormula Langlands.HarmonicAnalysis RestrictedTensor
open Langlands.UnitaryOccurrence KPArchRadial
open Langlands.Covering.CentralCover Langlands.Covering.GenuineAutomorphic
open NormalizedTwoCocycle.Extension (projection inl)
open scoped Classical
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
open Langlands.Global.ArchimedeanGL Langlands.TraceFormula.ArchimedeanUnitary
open Langlands.TraceFormula.IsotypicTrace

namespace KPTraceCoverData
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
local notation "D" => C.datum
private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance (i : KTheory.NumberFieldPlace K) :
    IsTopologicalGroup (C.datum.localCocycle i).Extension := C.group i
private local instance : TopologicalSpace C.datum.cocycle.Extension := C.datum.adelicTopology
private local instance : IsTopologicalGroup C.datum.cocycle.Extension :=
  C.datum.adelic_isTopologicalGroup C.levels
local notation "Z" => (D).cocycle.Extension
local notation "cov" => isFiniteCentralCovering_kpCoverProjection D C.levels C.proj
private local instance : AlgebraicGeometry.LocallyOfFiniteType (kpLinearScheme K (r+1)).X.hom := by
  have := (Langlands.GroupScheme.isConnectedReductive_generalLinear K (Fin (r+1))).smooth
  infer_instance
private local instance : MeasurableSpace Z := borel _
private local instance : BorelSpace Z := ⟨rfl⟩
private local instance : LocallyCompactSpace Z := (cov).locallyCompactSpace
private local instance : T2Space Z := (cov).t2Space
private local instance : SecondCountableTopology Z := (cov).secondCountableTopology
private local instance : (coverHaarMeasure cov).IsHaarMeasure := isHaarMeasure_coverHaarMeasure cov

open private wordIntegral from Langlands.Covering.KazhdanPatterson.KPLabelConvolutionWordProof
open Langlands.Unramified Langlands.BaseChange
variable (V : Finset (FinitePlace K))
local notation "W" => {v : FinitePlace K // v ∉ V}
local notation "Letter" => W × Fin (r+2) × Bool
local notation "σ₀" => fun w : W => kpFinitePlaceTwistedCocycle hζ w.val c C.hc C.ρ
variable (hv : ∀ w : {v : FinitePlace K // v ∉ V}, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈
    kpNumberFieldTamePlaces (K := K) n)
  (ϖ : ∀ w : {v : FinitePlace K // v ∉ V}, (HeightOneSpectrum.adicAbv K w.val).Completionˣ)
  (l : List ({v : FinitePlace K // v ∉ V} × Fin (r+2) × Bool))

/-- Ordered convolution by the same local tests and Haar measures as `tameWordOperator`. -/
def tameWordKernel (k : Z → ℂ) : Z → ℂ := by
  let G := fun w : W => ((σ₀) w).Extension
  let S := fun w : W => C.tameSplit w.val (hv w)
  let : ∀ w, TopologicalSpace (G w) := fun w => (S w).topology
  have : ∀ w, IsTopologicalGroup (G w) := fun w => (S w).isTopologicalGroup
  have : ∀ w, T2Space (G w) := fun w => (S w).t2Space
  have : ∀ w, LocallyCompactSpace (G w) := fun w => (S w).locallyCompactSpace
  have : ∀ w, SecondCountableTopology (G w) := fun w => localSplit_secondCountableTopology ((σ₀) w) (S w)
  let : ∀ w, MeasurableSpace (G w) := fun _ => borel _
  have : ∀ w, BorelSpace (G w) := fun _ => ⟨rfl⟩
  let μ : ∀ w, Measure (G w) := fun _ => Measure.haar
  let j := fun w : W => kpFinitePlaceTwistedAdelicEmbedding hζ w.val c C.hc C.ρ C.hJ C.s C.hs
  let U := fun w : W => kpLiftOpenSubgroup ((σ₀) w) (S w)
  let hU := fun w : W => isCompact_kpLiftOpenSubgroup (C.tameSplit_normalized w.val (hv w))
  let f := fun w : W => kpCoverStandardTest ((σ₀) w) (μ w) (U w) (hU w) (ϖ w)
  exact kpTraceInsertWord (X := fun s : Letter => G s.1) (fun s => μ s.1) (fun s => ⇑(j s.1))
    (fun s => ⇑(kpTraceWordTest (m := r) μ U hU f s)) l k

local notation "hLift" => WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c C.hc C.ρ C.hJ
  C.s C.hs C.hcoeff C.hTor
local notation "Q" => KPAutomorphicQuotient D C.rationalLift
local notation "I" => kpTraceCoverIntegral D C.levels C.proj C.rationalLift

theorem tameWordKernel.spec {k : Z → ℂ} (hk : Continuous k) (hK : HasCompactSupport k) :
    Continuous (C.tameWordKernel V hv ϖ l k) ∧ HasCompactSupport (C.tameWordKernel V hv ϖ l k) ∧
    (kpTraceAntiGenuine (inl (D).cocycle) C.ε k →
      kpTraceAntiGenuine (inl (D).cocycle) C.ε (C.tameWordKernel V hv ϖ l k)) ∧
    ∀ {ν : Measure Q} (hν : IsKPQuotientRightInvariant D C.rationalLift ν) [IsFiniteMeasure ν]
      (x : Lp ℂ 2 ν), C.tameWordOperator V hv ϖ hν l (I hν k x) = I hν (C.tameWordKernel V hv ϖ l k) x := by
  let G := fun w : W => ((σ₀) w).Extension
  let S := fun w : W => C.tameSplit w.val (hv w)
  let : ∀ w, TopologicalSpace (G w) := fun w => (S w).topology
  have : ∀ w, IsTopologicalGroup (G w) := fun w => (S w).isTopologicalGroup
  have : ∀ w, T2Space (G w) := fun w => (S w).t2Space
  have : ∀ w, LocallyCompactSpace (G w) := fun w => (S w).locallyCompactSpace
  have : ∀ w, SecondCountableTopology (G w) := fun w => localSplit_secondCountableTopology ((σ₀) w) (S w)
  let : ∀ w, MeasurableSpace (G w) := fun _ => borel _
  have : ∀ w, BorelSpace (G w) := fun _ => ⟨rfl⟩
  let μ : ∀ w, Measure (G w) := fun _ => Measure.haar
  let j := fun w : W => kpFinitePlaceTwistedAdelicEmbedding hζ w.val c C.hc C.ρ C.hJ C.s C.hs
  let U := fun w : W => kpLiftOpenSubgroup ((σ₀) w) (S w)
  let hU := fun w : W => isCompact_kpLiftOpenSubgroup (C.tameSplit_normalized w.val (hv w))
  let f := fun w : W => kpCoverStandardTest ((σ₀) w) (μ w) (U w) (hU w) (ϖ w)
  have hj (w : W) : Continuous (j w) := by
    have he : ⇑(j w) = (D).localEmbedding (.inl w.val) ∘ C.traceLocalEquiv w.val :=
      funext (C.traceLocalEquiv_embedding w.val)
    rw [he]
    exact ((D).continuous_localEmbedding C.levels _).comp (C.traceLocalHomeomorph w.val (S w)).symm.continuous
  let m := fun s : Letter => μ s.1
  let J := fun s : Letter => ⇑(j s.1)
  let B := fun s : Letter => kpTraceWordTest (m := r) μ U hU f s
  let b := fun s : Letter => ⇑(B s)
  have hJ : ∀ s, Continuous (J s) := fun s => hj s.1
  have hb : ∀ s, Continuous (b s) := fun s => (B s).continuous
  have hB : ∀ s, HasCompactSupport (b s) := fun s => (B s).hasCompactSupport
  have ht := kpTraceInsertWord.test (X := fun s : Letter => G s.1) m hJ hb hB hk hK l
  refine ⟨ht.1,ht.2,?_,?_⟩
  · intro hg a
    exact kpTraceInsertWord.covariant (X := fun s : Letter => G s.1) m J b l _
      ((D).cocycle.inl_mem_center a) _ (hg a)
  · intro ν hν hfin x
    let R := kpL2BoundedAction hν
    have hx : Continuous fun z => R z x := continuous_kpL2RightAction_orbit hν hLift
      C.levels C.proj (Nat.succ_ne_zero r) (fun a => Subtype.ext a.property) x
    let hc := fun w : W => C.continuous_twisted_orbit w.val (S w) ν hν hfin
    let P := fun s : Letter => kpLocalHeckeOperator hν (μ s.1) (j s.1) (hc s.1) (B s)
    exact wordIntegral (X := fun s : Letter => G s.1) m J b (coverHaarMeasure cov) R x hx hJ hb hB
      hk hK P (fun _ _ => rfl) l

variable (hr : 0 < r) (h1 : KPMezoAssumptionOne n (r+1) c) (g : SmoothCompactKernel K (r+1))
local notation "τ" => fun v : V => kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ
local notation "G" => fun v : V => ((τ) v).Extension
local notation "ε" => fun v : V => kpFinitePlaceCoefficientCharacter hζ v.val C.ε.val C.ε.property
variable (hV : V.Nonempty)
    (S : ∀ v : V, LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ)))
variable [MeasurableSpace (kpFiniteAdelicCover C.datum)] [BorelSpace (kpFiniteAdelicCover C.datum)]
  (η : Measure (kpFiniteAdelicCover C.datum)) [η.IsHaarMeasure]
  [MeasurableSpace (InfiniteAdelicGL K (r+1))] [BorelSpace (InfiniteAdelicGL K (r+1))]
  (β : Measure (InfiniteAdelicGL K (r+1))) [β.IsHaarMeasure]
variable {ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
  (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [hfin : IsFiniteMeasure ν]

/-- The two Haar conversion factors of the full test are unchanged by an outside word. -/
theorem tameWordOperator_fullTraceTest (x : Lp ℂ 2 ν) :
    letI : ∀ v, TopologicalSpace ((G) v) := fun v => (S v).topology
    letI : ∀ v, MeasurableSpace ((G) v) := fun _ => borel _
    haveI : ∀ v, BorelSpace ((G) v) := fun _ => ⟨rfl⟩
    ∀ (m : ∀ v, Measure ((G) v)) [∀ v, (m v).IsHaarMeasure] (u : ∀ v, SchwartzBruhat ((G) v)),
    (∀ v a z, u v (inl ((τ) v) a * z) = (((ε) v).val a : ℂ)⁻¹ * u v z) →
    (C.tameWordOperator V hv ϖ hν l ∘L C.fullTraceTest hr h1 V S β ν hν m u g) x =
      ((C.selectedCoverMass V hv hV S η m : ℂ) * C.traceProductScale hr h1 η β) •
        I hν (C.tameWordKernel V hv ϖ l (C.selectedAdelicKernel hr h1 V g (fun v => u v))) x := by
  let : ∀ v, TopologicalSpace ((G) v) := fun v => (S v).topology
  let : ∀ v, MeasurableSpace ((G) v) := fun _ => borel _
  have : ∀ v, BorelSpace ((G) v) := fun _ => ⟨rfl⟩
  intro m hm u hu
  have hk := selectedAdelicKernel.regular C hr h1 V g hv hV S u hu
  rw [ContinuousLinearMap.comp_apply, C.fullTraceTest_integral hr h1 V g hv hV S η β hν x m u hu,
    map_smul, (tameWordKernel.spec C V hv ϖ l hk.1 hk.2).2.2.2 hν x]

end KPTraceCoverData
end Langlands.KazhdanPatterson
