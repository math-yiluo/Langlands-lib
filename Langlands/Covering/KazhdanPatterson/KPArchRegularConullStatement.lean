import Langlands.Covering.KazhdanPatterson.KPArchRegularLiftStatement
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

/-- Over the pure archimedean cover, simultaneous regular semisimplicity of
all projected coordinates holds on an open set of full Haar measure. -/
def KPArchRegularConullStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty) (C : KPTraceCoverData hζ 2 0),
  letI := C.topology
  letI := C.group
  letI := C.datum.adelicTopology
  let Γ := kpPureArchimedeanSubgroup C.datum
  let p := kpPureArchimedeanProjection C.datum
  let reg := fun y : Γ => ∀ v, IsRegularSemisimple (infiniteCoordinates K 2 (p y) v)
  IsOpen {y | reg y} ∧
    ∀ [MeasurableSpace Γ] [BorelSpace Γ] (μ : Measure Γ) [μ.IsHaarMeasure], ∀ᵐ y ∂μ, reg y

end Langlands.KazhdanPatterson
