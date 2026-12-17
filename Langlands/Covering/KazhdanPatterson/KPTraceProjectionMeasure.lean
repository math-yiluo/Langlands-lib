import Langlands.Covering.KazhdanPatterson.KPTracePowerApplication
import Langlands.Covering.KazhdanPatterson.KPCentralizerUnimodularity

/-! # Normalizing the covering group measure by the norm-one projection -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory MeasureTheory.Measure Global Filter KTheory NumberField IsDedekindDomain
open NormalizedTwoCocycle.Extension (inl projection)
open scoped Classical
attribute [local instance] trivialCoefficientAction
namespace KPTraceCoverData
variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
set_option quotPrecheck false
local notation "D" => C.datum
set_option maxRecDepth 8192
local notation "P" => kpSplitCentreQuotientProjection D (Nat.succ_ne_zero r)
local notation "H" => AdelicGL.determinantNormOne K (r+1)
local notation "M" => (D).cocycle.Extension ⧸ kpSplitCentreLift D


/-- A two-sided Haar measure on the cover modulo positive scalars whose
pushforward is the chosen measure on the determinant norm-one subgroup. -/
def ProjectionMeasure [MeasurableSpace H] [MeasurableSpace M] (δ : Measure H) (μ : Measure M) : Prop :=
  letI := C.topology
  letI := (D).adelicTopology
  μ.IsHaarMeasure ∧ μ.IsMulRightInvariant ∧ μ.map P = δ

theorem exists_projectionMeasure [MeasurableSpace H] [MeasurableSpace M]
    (δ : Measure H) [BorelSpace H] [δ.IsHaarMeasure]
    [δ.IsMulRightInvariant] :
    letI := C.topology
    letI := (D).adelicTopology
    ∀ [BorelSpace M], ∃ μ, C.ProjectionMeasure δ μ := by
  let := C.topology
  let := C.group
  let := (D).adelicTopology
  let := (D).adelic_isTopologicalGroup C.levels
  intro _
  obtain ⟨_,_,_,_,_,_,h₂,hsc,_,hlc,_,_,_,htm,hkm,hsm⟩ := C.tensorTopology (Nat.succ_ne_zero r)
  let : SecondCountableTopology H := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : T2Space H := Topology.IsEmbedding.subtypeVal.t2Space
  have hp := isProperMap_kpSplitCentreQuotientProjection D C.levels C.proj
    (Nat.succ_ne_zero r) (fun a => Subtype.ext a.property)
  have hq := kpSplitCentreQuotientProjection_isOpenQuotientMap D C.levels C.proj (Nat.succ_ne_zero r)
  have hk : IsCompact ((P).ker : Set M) := hp.isCompact_preimage (isCompact_singleton (x := (1 : H)))
  have hi (μ : Measure M) [μ.IsHaarMeasure] : μ.IsMulRightInvariant :=
    isMulRightInvariant_of_openMap_compact_ker P hp.continuous hq.isOpenMap hk μ δ
  let μ : Measure M := Measure.haar
  have := hi μ
  have := (kpTraceProjection_haar D (Nat.succ_ne_zero r) C.levels C.proj
    (fun a => Subtype.ext a.property) μ).1
  let a := Measure.haarScalarFactor δ (μ.map P)
  have ha : 0 < a := Measure.haarScalarFactor_pos_of_isHaarMeasure _ _
  have hμ : (a • μ).IsHaarMeasure := IsHaarMeasure.nnreal_smul _ ha.ne'
  refine ⟨a • μ,hμ,hi _,?_⟩
  rw [Measure.map_smul]
  exact (Measure.isMulLeftInvariant_eq_smul δ (μ.map P)).symm
  exact hp.continuous.measurable.aemeasurable

end KPTraceCoverData
end Langlands.KazhdanPatterson
