import Langlands.Covering.KazhdanPatterson.KPTraceIrreduciblePowers
import Langlands.Covering.KazhdanPatterson.KPArchComplexSmoothing
import Langlands.TraceFormula.ArchimedeanUnitaryTraceClassProof
import Langlands.Analysis.TraceClassIdealProof

/-! # Transport of scaled power families and smoothing along topological isomorphisms -/
noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory _root_.MeasureTheory.Measure Filter _root_.Topology
open Langlands.Hecke
open Langlands.Global Langlands.Global.ArchimedeanGL Langlands.Analysis.OperatorIdeals
open Langlands.TraceFormula Langlands.TraceFormula.ArchimedeanUnitary KPArchRadial
open scoped ComplexConjugate

section Transport
variable {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [MeasurableSpace H] [BorelSpace H]

/-- The transport `y ↦ d · f (e⁻¹ y)` of a function `f` on `G` to `H` along a topological
group isomorphism `e : G ≃ₜ* H`, multiplied by the constant `d`. -/
def scaledTransport (e : G ≃ₜ* H) (d : ℂ) (f : G → ℂ) : H → ℂ :=
  fun y => d * f (e.symm y)

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup H]
  [MeasurableSpace H] [BorelSpace H] in
@[simp] theorem scaledTransport_apply (e : G ≃ₜ* H) (d : ℂ) (f : G → ℂ) (y : H) :
    scaledTransport e d f y = d * f (e.symm y) := rfl

/-- Inversion invariance is preserved by pushing a measure forward along a topological
isomorphism. -/
theorem isInvInvariant_map_continuousMulEquiv (e : G ≃ₜ* H) (μ : Measure G) [IsInvInvariant μ] :
    IsInvInvariant (μ.map e) := by
  constructor
  change Measure.map Inv.inv (μ.map e) = μ.map e
  have hem : Measurable (e : G → H) := (map_continuous e).measurable
  have hiH : Measurable (Inv.inv : H → H) := continuous_inv.measurable
  have hiG : Measurable (Inv.inv : G → G) := continuous_inv.measurable
  rw [Measure.map_map hiH hem]
  have he : ((Inv.inv : H → H) ∘ (e : G → H)) = (e : G → H) ∘ Inv.inv :=
    funext fun g => (map_inv e g).symm
  rw [he, ← Measure.map_map hem hiG]
  change Measure.map e μ.inv = _
  rw [Measure.inv_eq_self]

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
/-- The smoothing condition is preserved by a topological isomorphism, the pushforward
of the measure and multiplication of the test by a constant. -/
theorem KPTraceSmoothing.transport (e : G ≃ₜ* H) {μ : Measure G} {f : G → ℂ}
    (hf : KPTraceSmoothing μ f) (d : ℂ) :
    KPTraceSmoothing (μ.map e) (scaledTransport e d f) := by
  intro E _ _ _ π hn hc hi
  obtain ⟨Y, hY, hYe⟩ := hf (π.comp (e : G →* H)) (fun g x => hn (e g) x)
    (fun x => (hc x).comp e.continuous)
    ⟨hi.1, fun W hW hW' => hi.2 W hW fun h w hw => by
      simpa using hW' (e.symm h) w hw⟩
  refine ⟨d • Y, isTraceClass_smul d Y hY, fun x => ?_⟩
  have hm : μ.map e = μ.map e.toHomeomorph.toMeasurableEquiv := rfl
  change d • Y x = _
  rw [hm, integral_map_equiv, hYe x, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  change d • (f g • π (e g) x) = (d * f (e.symm (e g))) • π (e g) x
  rw [ContinuousMulEquiv.symm_apply_apply, mul_smul]

variable [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H]

/-- A scaled power family is transported by a topological isomorphism and the pushforward
measure; multiplying all members by `d > 0` multiplies the scale by `d`. -/
theorem IsScaledPowerFamily.transport (e : G ≃ₜ* H) {μ : Measure G} [IsHaarMeasure μ]
    {F : ℕ → G → ℂ} {a : ℝ} (hF : IsScaledPowerFamily μ F a) {d : ℝ} (hd : 0 < d) :
    IsScaledPowerFamily (μ.map e) (fun j => scaledTransport e d (F j)) (d * a) := by
  show IsScaledPowerFamily (μ.map e) (fun j y => (d : ℂ) * F j (e.symm y)) (d * a)
  have : (μ.map e).IsHaarMeasure := e.isHaarMeasure_map μ
  have hc : Continuous (fun y => (d : ℂ) * F 0 (e.symm y)) :=
    continuous_const.mul (hF.2.1.comp e.symm.continuous)
  have hs : HasCompactSupport (fun y => (d : ℂ) * F 0 (e.symm y)) :=
    (hF.2.2.1.comp_homeomorph e.symm.toHomeomorph).mul_left
  refine ⟨mul_pos hd hF.1, hc, hs, fun y => ?_, fun j => ?_⟩
  · change (d : ℂ) * F 0 (e.symm y⁻¹) = conj ((d : ℂ) * F 0 (e.symm y))
    rw [map_inv, hF.2.2.2.1, map_mul, Complex.conj_ofReal]
  induction j with
  | zero => simp
  | succ j ih =>
    rw [positiveConvolutionPower_succ _ hc hs, ih]
    funext y
    have hm : μ.map e = μ.map e.toHomeomorph.toMeasurableEquiv := rfl
    have he := hF.convolution 0 j (e.symm y)
    rw [zero_add] at he
    rw [convolutionIntegral, hm, integral_map_equiv]
    calc
      _ = ((d : ℂ) ^ 2 * ((↑(d * a) : ℂ) ^ j)) * convolutionIntegral μ (F 0) (F j) (e.symm y) := by
        rw [convolutionIntegral, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun g => ?_)
        change (d : ℂ) * F 0 (e.symm (e g)) * (((↑(d * a) : ℂ) ^ j) *
          ((d : ℂ) * F j (e.symm ((e g)⁻¹ * y)))) = _
        rw [ContinuousMulEquiv.symm_apply_apply, map_mul, map_inv,
          ContinuousMulEquiv.symm_apply_apply]
        ring
      _ = _ := by
        rw [he, Pi.smul_apply, smul_eq_mul, pow_succ, Complex.ofReal_mul]
        ring

end Transport

section Archimedean
variable {F : Type} [Field F] [NumberField F] {n : ℕ}
  [MeasurableSpace (InfiniteAdelicGL F n)] [BorelSpace (InfiniteAdelicGL F n)]

omit [NumberField F] [MeasurableSpace (InfiniteAdelicGL F n)]
  [BorelSpace (InfiniteAdelicGL F n)] in
/-- An isometric strongly continuous action is jointly continuous. -/
private theorem isContinuousRepresentation_of_isometric {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (π : InfiniteAdelicGL F n →* (E →L[ℂ] E))
    (hn : ∀ g x, ‖π g x‖ = ‖x‖) (hc : ∀ x, Continuous fun g => π g x) :
    Langlands.Archimedean.IsContinuousRepresentation π := by
  unfold Langlands.Archimedean.IsContinuousRepresentation
  rw [continuous_iff_continuousAt]
  rintro ⟨g₀, v₀⟩
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun p : InfiniteAdelicGL F n × E => ‖p.2 - v₀‖) (𝓝 (g₀, v₀)) (𝓝 0) := by
    have hcont : Continuous (fun p : InfiniteAdelicGL F n × E => ‖p.2 - v₀‖) :=
      (continuous_snd.sub continuous_const).norm
    have h0 : (0 : ℝ) = ‖(g₀, v₀).2 - v₀‖ := (norm_eq_zero.2 (sub_self v₀)).symm
    rw [h0]
    exact hcont.tendsto (g₀, v₀)
  have h2 : Tendsto (fun p : InfiniteAdelicGL F n × E => ‖π p.1 v₀ - π g₀ v₀‖)
      (𝓝 (g₀, v₀)) (𝓝 0) := by
    have hcont : Continuous (fun p : InfiniteAdelicGL F n × E => ‖π p.1 v₀ - π g₀ v₀‖) :=
      (((hc v₀).comp continuous_fst).sub continuous_const).norm
    have h0 : (0 : ℝ) = ‖π (g₀, v₀).1 v₀ - π g₀ v₀‖ := (norm_eq_zero.2 (sub_self _)).symm
    rw [h0]
    exact hcont.tendsto (g₀, v₀)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun p => ?_) (by have h := h1.add h2; rwa [add_zero] at h)
  calc ‖π p.1 p.2 - π g₀ v₀‖ = ‖π p.1 (p.2 - v₀) + (π p.1 v₀ - π g₀ v₀)‖ := by
        rw [map_sub]; abel_nf
    _ ≤ ‖π p.1 (p.2 - v₀)‖ + ‖π p.1 v₀ - π g₀ v₀‖ := norm_add_le _ _
    _ = ‖p.2 - v₀‖ + ‖π p.1 v₀ - π g₀ v₀‖ := by rw [hn]

/-- Smooth compactly supported kernels on `GL_n(F ⊗ ℝ)` satisfy the smoothing condition,
for every Haar measure: this is Harish-Chandra's trace class theorem
`archimedeanUnitaryTraceClass`. -/
theorem kpTraceSmoothing_smoothCompactKernel (μ : Measure (InfiniteAdelicGL F n))
    [μ.IsHaarMeasure] (f : SmoothCompactKernel F n) : KPTraceSmoothing μ f.val.val := by
  intro E _ _ _ π hn hc hi
  have hu : IsIrreducibleUnitaryRepresentation π := by
    refine ⟨⟨isContinuousRepresentation_of_isometric π hn hc, fun g x y => ?_⟩, hi⟩
    exact (⟨(π g).toLinearMap, hn g⟩ : E →ₗᵢ[ℂ] E).inner_map_map x y
  obtain ⟨B, hB, hBt⟩ := archimedeanUnitaryTraceClass.{0, 0} F n μ E π hu f
  exact ⟨B, hBt, hB⟩

end Archimedean
end Langlands.KazhdanPatterson
