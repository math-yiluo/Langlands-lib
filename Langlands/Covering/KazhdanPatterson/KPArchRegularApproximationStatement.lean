import Langlands.Covering.KazhdanPatterson.KPArchRegularLiftStatement
import Langlands.Geometry.Manifold.LocalHomeomorphManifold
import Langlands.Covering.KazhdanPatterson.KPLabelRestrictedActionStatement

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
open Langlands.Analysis Filter

/-- A smooth transition away from the singular locus at all infinite places.
The scalar depends only on the conjugacy class of the projected element. -/
def kpArchRegularCutoff {K : Type} [Field K] [NumberField K]
    (m : ℕ) (g : InfiniteAdelicGL K 2) : ℝ :=
  Real.smoothTransition (m * ‖kpArchRootWeyl g‖ - 1)

/-- Regular approximations of anti-genuine tests with exact ordinary pullback
and convergence against all locally integrable densities on the cover. -/
def KPArchRegularApproximationStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty) (C : KPTraceCoverData hζ 2 0),
  letI := C.topology
  letI := C.group
  letI := C.datum.adelicTopology
  let Γ := kpPureArchimedeanSubgroup C.datum
  let p := kpPureArchimedeanProjection C.datum
  let j := kpPureArchimedeanInl C.datum
  let e := archimedeanGLCoordinates K 2
  let I := 𝓘(ℝ, ArchimedeanMatrix K 2)
  let reg := fun g => ∀ v, IsRegularSemisimple (infiniteCoordinates K 2 g v)
  let c := kpArchRegularCutoff (K := K)
  (∀ g, (∀ m, c m g ∈ Set.Icc 0 1) ∧ Monotone (fun m => c m g) ∧
    (∀ m z, c m (z * g * z⁻¹) = c m g) ∧ (reg g → ∀ᶠ m in atTop, c m g = 1)) ∧
  ∃ h : IsLocalHomeomorph (e ∘ p),
  letI : ChartedSpace (ArchimedeanMatrix K 2) Γ := h.liftedChartedSpace
  LieGroup I ∞ Γ ∧
  ∀ b : ManifoldTestFunction I Γ,
    (∀ a x, b.val (j a * x) = (C.ε.val a : ℂ)⁻¹ * b.val x) →
    ∃ (d : ℕ → ManifoldTestFunction I Γ) (u : ℕ → SmoothCompactKernel K 2),
      (∀ m, (∀ x, (d m).val x = (c m (p x) : ℂ) * b.val x) ∧
        (∀ a x, (d m).val (j a * x) = (C.ε.val a : ℂ)⁻¹ * (d m).val x) ∧
        tsupport (d m).val ⊆ tsupport b.val ∧
        (∀ x ∈ tsupport (d m).val, reg (p x)) ∧
        (u m).val.val = kpArchRegularPullback C (d m).val ∧
        ∀ g, (u m).val.val g = (c m (g ^ n) : ℂ) * kpArchRegularPullback C b.val g) ∧
      ∀ [MeasurableSpace Γ] [BorelSpace Γ] (μ : Measure Γ) [μ.IsHaarMeasure]
        (Θ : Γ → ℂ), LocallyIntegrable Θ μ →
          Tendsto (fun m => ∫ x, (d m).val x * Θ x ∂μ) atTop (𝓝 (∫ x, b.val x * Θ x ∂μ))

end Langlands.KazhdanPatterson
