import Langlands.Covering.KazhdanPatterson.KPArchRegularApproximationStatement

/-! # The graph of regular transfer in any real Lie group atlas -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson
open Langlands.Global Langlands.Global.ArchimedeanGL Langlands.Analysis KPArchRadial JacquetLanglands
open BaseChange KTheory NumberField _root_.MeasureTheory Filter
open scoped Classical Real _root_.Topology Manifold ContDiff
attribute [local instance] trivialCoefficientAction

/-- For any real Lie group atlas on the cover, the regular pullback defines
an everywhere defined graph over the anti-genuine tests of regular projected
support. Its domain approximates arbitrary anti-genuine tests in pairings
with locally integrable functions. -/
def KPArchRegularGraphStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty) (C : KPTraceCoverData hζ 2 0),
  letI := C.topology
  letI := C.group
  letI := C.datum.adelicTopology
  let Γ := kpPureArchimedeanSubgroup C.datum
  let p := kpPureArchimedeanProjection C.datum
  let j := kpPureArchimedeanInl C.datum
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E Γ] [LieGroup 𝓘(ℝ, E) ∞ Γ],
  let T := ManifoldTestFunction 𝓘(ℝ, E) Γ
  let anti := fun b : T => ∀ a x, b.val (j a * x) = (C.ε.val a : ℂ)⁻¹ * b.val x
  let reg := fun b : T => ∀ x ∈ tsupport b.val, ∀ v,
    IsRegularSemisimple (infiniteCoordinates K 2 (p x) v)
  ∃ M : Submodule ℂ (T × SmoothCompactKernel K 2),
    (∀ b u, (b, u) ∈ M ↔ anti b ∧ reg b ∧ u.val.val = kpArchRegularPullback C b.val) ∧
    (∀ b, anti b → reg b → ∃! u, (b, u) ∈ M) ∧
    ∀ b, anti b → ∃ (d : ℕ → T) (u : ℕ → SmoothCompactKernel K 2),
      (∀ m, (d m, u m) ∈ M ∧ tsupport (d m).val ⊆ tsupport b.val ∧
        (∀ x, (d m).val x = (kpArchRegularCutoff m (p x) : ℂ) * b.val x) ∧
        ∀ g, (u m).val.val g = (kpArchRegularCutoff m (g ^ n) : ℂ) * kpArchRegularPullback C b.val g) ∧
      ∀ [MeasurableSpace Γ] [BorelSpace Γ] (μ : Measure Γ) [μ.IsHaarMeasure]
        (Θ : Γ → ℂ), LocallyIntegrable Θ μ →
          Tendsto (fun m => ∫ x, (d m).val x * Θ x ∂μ) atTop (𝓝 (∫ x, b.val x * Θ x ∂μ))

end Langlands.KazhdanPatterson
