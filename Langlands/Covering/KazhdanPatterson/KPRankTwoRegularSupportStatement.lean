import Langlands.Covering.KazhdanPatterson.KPRankTwoRegularPowerOrbitStatement
import Langlands.Covering.KazhdanPatterson.KPRankTwoSemisimpleAsymptotic
import Langlands.Covering.KazhdanPatterson.KPArchJointCoordinates

/-! # Regular class support of the two split averages -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory Global KTheory BaseChange JacquetLanglands KPArchRadial RankTwoMoments
open TraceFormula
open NormalizedTwoCocycle.Extension (inl)
open scoped NNReal Classical CompactlySupported
attribute [local instance] trivialCoefficientAction

/-- An infinite factor supported over regular elements excludes singular
classes on the cover. Its regular pullback excludes even roots of singular
powers. The split average also retains anti-genuineness. -/
def KPRankTwoRegularSupportStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty) (C : KPTraceCoverData hζ 2 0),
  letI := C.topology
  letI := C.group
  letI := C.datum.adelicTopology
  haveI := C.datum.adelic_isTopologicalGroup C.levels
  let Γ := kpPureArchimedeanSubgroup C.datum
  let p := kpPureArchimedeanProjection C.datum
  let hr := (by decide : (2 : ℕ) ≠ 0)
  let d := kpTraceCoverSplit C.datum C.levels C.proj hr (fun b => Subtype.ext b.property)
  ∀ [MeasurableSpace ℝ≥0ˣ] [BorelSpace ℝ≥0ˣ] (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure]
    (b : Γ → ℂ) (k : C.datum.cocycle.Extension → ℂ)
    (f : ∀ v : FinitePlace K, GeneralLinear 2 (KTheory.placeCompletion K (.inl v)) → ℂ),
    (∀ g ∈ tsupport b, ∀ v, IsRegularSemisimple (infiniteCoordinates K 2 (p g) v)) →
    (∀ a y, k (inl C.datum.cocycle a * y) = (C.ε.val a : ℂ)⁻¹ * k y) →
    (∀ (g : Γ) (y : kpFiniteAdelicCover C.datum), k (g.val * y.val) ≠ 0 → b g ≠ 0) →
  let a := kpArchRegularPullback C b ∘ (jointCoordinates K).symm
  ∀ (F : C_c(↥(AdelicGL.determinantNormOne K 2), ℂ))
    (U : C_c(C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum, ℂ)),
    ⇑F = kpTraceNormalizedSplit (kpTraceNormSplit hr).symm α 1 (kpJointFullLinearTest a f) →
    ⇑U = kpTraceNormalizedSplit d α (n : ℂ) k →
    (∀ d₀ ∈ ordinaryClasses K F, IsRegularClass (kpTraceClassPower n d₀)) ∧
    (∀ d₀ ∈ coveringClasses C U, IsRegularClass d₀) ∧
    kpTraceAntiGenuine ((QuotientGroup.mk' (kpSplitCentreLift C.datum)).comp (inl C.datum.cocycle)) C.ε U

end Langlands.KazhdanPatterson
