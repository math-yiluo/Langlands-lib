import Langlands.Covering.KazhdanPatterson.KPArchRegularLiftStatement
import Langlands.Geometry.Manifold.LocalHomeomorphManifold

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
open scoped Manifold ContDiff Matrix.Norms.Operator

/-- In charts lifted from mixed real and complex coordinates, the signed power
lift is smooth at regular powers, and every smooth compact covering test with
everywhere regular projected support pulls back to a smooth compact test. -/
def KPArchRegularSmoothStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty) (C : KPTraceCoverData hζ 2 0),
  letI := C.topology
  letI := C.group
  letI := C.datum.adelicTopology
  let Γ := kpPureArchimedeanSubgroup C.datum
  let p := kpPureArchimedeanProjection C.datum
  let e := archimedeanGLCoordinates K 2
  let I := 𝓘(ℝ, ArchimedeanMatrix K 2)
  let reg := fun g => ∀ v, IsRegularSemisimple (infiniteCoordinates K 2 g v)
  ∃ h : IsLocalHomeomorph (e ∘ p),
  letI : ChartedSpace (ArchimedeanMatrix K 2) Γ := h.liftedChartedSpace
  LieGroup I ∞ Γ ∧
  (∀ x, reg (e.symm x ^ n) → ContMDiffAt I I ∞ (kpArchCorrectedPower C ∘ e.symm) x) ∧
  ∀ b : Γ → ℂ, ContMDiff I 𝓘(ℝ, ℂ) ∞ b → HasCompactSupport b →
    (∀ y ∈ tsupport b, reg (p y)) →
    ∃ u : SmoothCompactKernel K 2, u.val.val = kpArchRegularPullback C b

end Langlands.KazhdanPatterson
