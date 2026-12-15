import Langlands.Covering.KazhdanPatterson.KPFiniteTestRestrictionProof
import Langlands.Covering.KazhdanPatterson.KPTraceSummand
import Langlands.Covering.KazhdanPatterson.KPTraceInfiniteFactor
import Langlands.Covering.KazhdanPatterson.KPTraceOutsideLine
import Langlands.Covering.KazhdanPatterson.KPSummandProductTraceProof
import Langlands.Covering.KazhdanPatterson.KPGenuineArchimedeanFactorProof

/-! # Character weights for the trace test on the KP cover -/
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option quotPrecheck false

namespace Langlands.KazhdanPatterson.KPTraceCoverData

open _root_.MeasureTheory Langlands.Global NumberField IsDedekindDomain KTheory
open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.Global.ArchimedeanGL
open Langlands.TraceFormula.ArchimedeanUnitary Langlands.HarmonicAnalysis
open GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)
open scoped Classical RestrictedProduct

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
  (hr : 0 < r) (h1 : KPMezoAssumptionOne n (r+1) c)
  (V : Finset (HeightOneSpectrum (𝓞 K)))
local notation "U" => kpOutsideLevel C.datum.liftedLevel (Set.range (selected V))
local notation "ι" => (fun v : V => C.traceFiniteInclusion v.val)
local notation "σ" => (fun v : V => kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ)
local notation "G" => (fun v : V => ((σ) v).Extension)
local notation "A" => InfiniteAdelicGL K (r+1)
local notation "j" => C.traceFiniteMap
local notation "jInf" => C.traceInfiniteMap hr h1
variable (D : ∀ v : V, LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ)))

local notation "Q" => KPAutomorphicQuotient C.datum C.rationalLift
local notation "e" => C.ε.val
variable [MeasurableSpace (InfiniteAdelicGL K (r+1))] [BorelSpace (InfiniteAdelicGL K (r+1))]
  (m : Measure (InfiniteAdelicGL K (r+1))) [m.IsHaarMeasure]

open Langlands.UnitaryOccurrence Langlands.TraceFormula.IsotypicTrace
open scoped _root_.InnerProductSpace

local notation "k" => (fun v : V => kpFinitePlaceTwistedAdelicEmbedding hζ v.val c C.hc C.ρ C.hJ C.s C.hs)

/-- The selected local characters give the finite part of the weight for
all labels, with the same archimedean functional `z` throughout. -/
def TraceWeightFactor :
    letI := C.topology
    ∀ {ν : Measure Q} (_hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν]
      (_B : Set (Submodule ℂ (Lp ℂ 2 ν))) (_X : Submodule ℂ (Lp ℂ 2 ν))
      (_z : SmoothCompactKernel K (r+1) → ℂ), Prop := by
  let := C.topology
  let : ∀ v, TopologicalSpace (G v) := fun v => (D v).topology
  let : ∀ v, MeasurableSpace (G v) := fun _ => borel _
  have : ∀ v, BorelSpace (G v) := fun _ => ⟨rfl⟩
  have : ∀ v, SecondCountableTopology (G v) := fun v => localSplit_secondCountableTopology (σ v) (D v)
  have : ∀ v, IsTopologicalGroup (G v) := fun v => (D v).isTopologicalGroup
  have : ∀ v, T2Space (G v) := fun v => (D v).t2Space
  have : ∀ v, LocallyCompactSpace (G v) := fun v => (D v).locallyCompactSpace
  have : ∀ v, TotallyDisconnectedSpace (G v) := fun v => by
    let F := (HeightOneSpectrum.adicAbv K v.val).Completion
    have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (r + 1)
    exact (D v).totallyDisconnectedSpace
  intro ν hν hfin B X z
  exact ∀ (d : Submodule ℂ (Lp ℂ 2 ν) → ℝ) (t : ℝ)
    (μ : ∀ v, Measure (G v)) [∀ v, (μ v).IsHaarMeasure]
    (f : ∀ v, SchwartzBruhat (G v)) (g : SmoothCompactKernel K (r+1))
    (M : V → Type) [∀ v, AddCommGroup (M v)] [∀ v, Module ℂ (M v)]
    (δ : ∀ v, Representation ℂ (G v) (M v)) (ha : ∀ v, IsAdmissible (δ v)),
    (∀ v, IsKPL2RightTranslationIsotypic ν hν (δ v) (k v) X ∧ (δ v).IsIrreducible) →
    kpDiscreteTraceWeight B (C.traceTest hr h1 V D m ν hν B d t μ f g) X =
      (if d X = t then ∏ v, Character.distribution (μ v) (δ v) (ha v) (f v) else 0) * z g


set_option backward.isDefEq.respectTransparency false in
/-- A single irreducible archimedean representation supplies the weight for
all tests on a genuine summand spherical outside the selected places. -/
theorem exists_traceWeightFactor :
    letI := C.topology
    ∀ {ν : Measure Q} (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν]
      {B : Set (Submodule ℂ (Lp ℂ 2 ν))},
    (∀ Y ∈ B, IsIrreducibleSubrepresentation (kpL2RightAction ν hν) Y) →
    B.Pairwise (fun X Y => X ⟂ Y) → ∀ {X : Submodule ℂ (Lp ℂ 2 ν)}, X ∈ B →
    IsKPDiscreteAutomorphicRepresentation ν hν e X →
    (∀ b ∉ Set.range (selected V), b ∉ kpArchimedeanPlaces K → C.OutsideLine b hν X) →
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E) (_ : CompleteSpace E)
      (τ : A →* (E →L[ℂ] E)) (Z : SmoothCompactKernel K (r+1) → (E →L[ℂ] E)),
      IsIrreducibleUnitaryRepresentation τ ∧ (∀ g, IsIntegratedOperator m τ g (Z g)) ∧
      C.TraceWeightFactor hr h1 V D m hν B X (fun g => operatorTrace (Z g)) := by
  let := C.topology
  have : ∀ b, IsTopologicalGroup (C.datum.localCocycle b).Extension := C.group
  let : ∀ v, TopologicalSpace (G v) := fun v => (D v).topology
  let : ∀ v, MeasurableSpace (G v) := fun _ => borel _
  have : ∀ v, BorelSpace (G v) := fun _ => ⟨rfl⟩
  have : ∀ v, SecondCountableTopology (G v) := fun v => localSplit_secondCountableTopology (σ v) (D v)
  have : ∀ v, IsTopologicalGroup (G v) := fun v => (D v).isTopologicalGroup
  have : ∀ v, T2Space (G v) := fun v => (D v).t2Space
  have : ∀ v, LocallyCompactSpace (G v) := fun v => (D v).locallyCompactSpace
  have : ∀ v, TotallyDisconnectedSpace (G v) := fun v => by
    let F := (HeightOneSpectrum.adicAbv K v.val).Completion
    have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (r + 1)
    exact (D v).totallyDisconnectedSpace
  intro ν hν hfin B hB ho X hX hx hout
  have : CompleteSpace X := hx.2.1.completeSpace_coe
  obtain ⟨P, hi, _, hlevel⟩ := kpGenuineArchimedeanFactor K n hζ r c C.hc C.ρ C.J C.hJ C.s C.hs C.hcoeff C.hTor
    C.levels C.proj ν hν hfin e C.ε.property X hx
  have : CompleteSpace P := hi.2.1.completeSpace_coe
  obtain ⟨τ, Z, hirr, hz⟩ := C.summand_infiniteFactor hr h1 m hν hx P hi
  refine ⟨P, inferInstance, inferInstance, inferInstance, τ, Z, hirr, fun g => (hz g).1, ?_⟩
  intro d t μ hμ f g M hM hM' δ ha hδ
  have hδ' (v : V) : IsKPL2RightTranslationIsotypic ν hν (δ v) ((j).comp (ι v)) X ∧
      (δ v).IsIrreducible := by
    rw [show (j).comp (ι v) = k v from MonoidHom.ext (C.traceFiniteMap_inclusion v.val)]
    exact hδ v
  have hδ'' (v : V) : (δ v).IsIrreducible ∧ IsKPL2RightTranslationIsotypic ν hν (δ v)
      ((C.datum.localEmbedding (selected V v)).comp (C.traceLocalEquiv v.val).toMonoidHom) X := by
    rw [← show k v = (C.datum.localEmbedding (selected V v)).comp (C.traceLocalEquiv v.val).toMonoidHom
      from MonoidHom.ext (C.traceLocalEquiv_embedding v.val)]
    exact (hδ v).symm
  obtain ⟨hn, hc, hne, htr⟩ := kpSummandProductTrace K n (r+1) (rootsOfUnity n K) C.datum C.rationalLift
    (Nat.succ_ne_zero _) (fun z => Subtype.ext ((mem_rootsOfUnity n (z : Kˣ)).mp z.property))
    (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c C.hc C.ρ C.hJ C.s C.hs
      C.hcoeff C.hTor) C.levels C.proj ν hν X hx.2 P hi hlevel V (selected V)
    (fun v => inl_notMem_kpArchimedeanPlaces v.val) hout G μ (fun v => C.traceLocalEquiv v.val)
    (fun v => (C.traceLocalHomeomorph v.val (D v)).symm.continuous) M δ ha hδ''
  obtain ⟨_, hcomm, hint, htc⟩ := hz g
  refine kpLabelTestOperator_distribution hν e B d t jInf (C.continuous_infinite_orbit hr h1 ν hν hfin)
    m g j ι U μ (C.continuous_finite_orbit V D ν hν hfin) f δ ha kpFiniteTestRestriction (C.outside_commute V)
    (C.infinite_finite_commute hr h1)
    (fun v _ hv => C.traceFiniteInclusion_commute v.val (fun he => hv (Subtype.ext he)))
    hB ho hX hx hδ' _ hcomm ?_
  exact ⟨hn, hc, hne, fun f' => (htr _ (Z g) hcomm hint htc f').2⟩

end Langlands.KazhdanPatterson.KPTraceCoverData
