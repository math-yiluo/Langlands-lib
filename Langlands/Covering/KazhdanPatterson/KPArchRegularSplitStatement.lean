import Langlands.Covering.KazhdanPatterson.KPArchRegularLiftStatement
import Langlands.Covering.KazhdanPatterson.KPJointSplitAverage

/-! # Positive scalar averages of a regular power pullback -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Global.ArchimedeanGL KPArchRadial JacquetLanglands
open BaseChange KTheory NumberField TraceFormula QuotientIntegration _root_.MeasureTheory
open GlobalClassFieldTheory.Reciprocity LocalClassField
open NormalizedTwoCocycle.Extension (inl)
open scoped Classical Real _root_.Topology
attribute [local instance] trivialCoefficientAction
open scoped NNReal

/-- Dilation by a positive scalar downstairs induces dilation by its power
upstairs. The two averages therefore match on each regular power orbit. -/
def KPArchRegularSplitStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty) (C : KPTraceCoverData hζ 2 0),
  letI := C.topology
  letI := C.group
  letI := C.datum.adelicTopology
  haveI := C.datum.adelic_isTopologicalGroup C.levels
  let Γ := kpPureArchimedeanSubgroup C.datum
  let e := infiniteCoordinates K 2
  let p := kpPureArchimedeanProjection C.datum
  ∀ z : ℝ≥0ˣ →* Γ, Continuous z →
    (∀ t v, (z t).val.right (.inr v) = splitScalar v t) →
  (∀ g : InfiniteAdelicGL K 2, (∀ v, IsRegularSemisimple (e (g ^ n) v)) →
    ∀ t : ℝ≥0ˣ, kpArchCorrectedPower C (p (z t) * g) = z (t ^ n) * kpArchCorrectedPower C g ∧
      ∀ b : Γ → ℂ, kpArchRegularPullback C b (p (z t) * g) =
        kpArchRegularPullback C (fun y => b (z (t ^ n) * y)) g) ∧
  ∀ x : GeneralLinear 2 K, IsRegularSemisimple (x ^ n) →
    ∃ a, kpTraceStarFamily C x a ∧
    let Q := ∀ v : NumberField.InfinitePlace K,
      LeftQuotient (glCentralizer (baseChange K (placeCompletion K (.inr v)) 2 x))
    let w := fun y : GeneralLinear 2 K => ∏ v : NumberField.InfinitePlace K, (kpTracePlaceWeyl y (.inr v) : ℂ)
    ∀ [MeasurableSpace ℝ≥0ˣ] (α : Measure ℝ≥0ˣ) (b : Γ → ℂ) (q : Q),
      w x * kpJointSplitSource α (kpArchRegularPullback C b ∘ e.symm) (fun v => linearOrbit x v (q v)) =
        w (x ^ n) * ∫ t, b (z (t ^ n) * jointStarOrbit C x a q) ∂α

end Langlands.KazhdanPatterson
