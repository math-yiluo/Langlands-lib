import Langlands.Covering.KazhdanPatterson.KPLeviActionAverage
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Group.Prod

/-! # Compact integrated actions and finite measure averages -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Langlands.KazhdanPatterson
open Langlands.Analysis MeasureTheory MeasureTheory.Measure

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {M : Type} [Group M] [TopologicalSpace M] [MeasurableSpace M]

/-- Compactness of all continuous compactly supported integrated operators. -/
def HasCompactIntegratedAction (ρ : Representation ℂ M E) (hn : ∀ g x, ‖ρ g x‖ = ‖x‖)
    (hm : ∀ x, StronglyMeasurable fun g => ρ g x) (μ : Measure M) : Prop :=
  ∀ f : M → ℂ, Continuous f → HasCompactSupport f → ∀ hf : Integrable f μ,
    IsCompactOperator (integratedIsometricAction μ (boundedAction ρ hn) hn
      (fun x => (hm x).aestronglyMeasurable) f hf)

namespace HasCompactIntegratedAction
variable {ρ : Representation ℂ M E} {hn : ∀ g x, ‖ρ g x‖ = ‖x‖}
  {hm : ∀ x, StronglyMeasurable fun g => ρ g x} {μ : Measure M}
  [NormalSpace M] [BorelSpace M] [R1Space M] [WeaklyLocallyCompactSpace M] [μ.Regular]

/-- Extend compactness by continuity in the L¹ norm. -/
theorem integrable (h : HasCompactIntegratedAction ρ hn hm μ) (f : M → ℂ) (hf : Integrable f μ) :
    IsCompactOperator (integratedIsometricAction μ (boundedAction ρ hn) hn
      (fun x => (hm x).aestronglyMeasurable) f hf) := by
  let T := fun (g : M → ℂ) (hg : Integrable g μ) => integratedIsometricAction μ (boundedAction ρ hn)
    hn (fun x => (hm x).aestronglyMeasurable) g hg
  have hs : IsClosed {A : E →L[ℂ] E | IsCompactOperator A} := isClosed_setOfPred_isCompactOperator
  change T f hf ∈ {A : E →L[ℂ] E | IsCompactOperator A}
  rw [← hs.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨g,hgs,hle,hgc,hg⟩ := hf.exists_hasCompactSupport_integral_sub_le (half_pos hε)
  refine ⟨T g hg,h g hgc hgs hg,?_⟩
  have he : T f hf - T g hg = T (f - g) (hf.sub hg) := by
    ext x
    change (∫ a, f a • ρ a x ∂μ) - (∫ a, g a • ρ a x ∂μ) = ∫ a, (f a - g a) • ρ a x ∂μ
    have hi (k : M → ℂ) (hk : Integrable k μ) : Integrable (fun a => k a • ρ a x) μ :=
      isometricActionIntegrand_integrable μ (boundedAction ρ hn) hn
        (fun y => (hm y).aestronglyMeasurable) k hk x
    simp only [sub_smul, integral_sub (hi f hf) (hi g hg)]
  rw [dist_eq_norm, he]
  exact lt_of_le_of_lt (integratedIsometricAction_norm_le μ (boundedAction ρ hn) hn
    (fun y => (hm y).aestronglyMeasurable) (f - g) (hf.sub hg)) (hle.trans_lt (half_lt_self hε))

variable [SigmaFinite μ]

/-- A finite absolutely continuous measure also gives a compact average. -/
theorem average (h : HasCompactIntegratedAction ρ hn hm μ) {η : Measure M}
    [IsFiniteMeasure η] (he : η ≪ μ) : IsCompactOperator (blockActionAverage ρ hn hm η) := by
  let f : M → ℂ := fun t => ((η.rnDeriv μ t).toReal : ℂ)
  have hi : Integrable (fun t => (η.rnDeriv μ t).toReal) μ := by
    simpa only [mul_one] using (integrable_toReal_rnDeriv_mul_iff he).mpr (integrable_const (1 : ℝ))
  have hf : Integrable f μ := hi.ofReal
  have hT : blockActionAverage ρ hn hm η = integratedIsometricAction μ (boundedAction ρ hn) hn
      (fun x => (hm x).aestronglyMeasurable) f hf := by
    ext x
    rw [blockActionAverage.apply]
    change (∫ t, ρ t x ∂η) = ∫ t, f t • ρ t x ∂μ
    simpa only [f, Complex.coe_smul] using
      (integral_rnDeriv_smul (f := fun t => ρ t x) he).symm
  rw [hT]
  exact h.integrable f hf

/-- Push a finite piece of left invariant measure through a surjective
measurable homomorphism. The kernel need not have finite volume. -/
theorem map_average [MeasurableMul₂ M] [MeasurableInv M] [IsMulLeftInvariant μ]
    (h : HasCompactIntegratedAction ρ hn hm μ) (hμ : μ ≠ 0)
    {D : Type} [Group D] [MeasurableSpace D] [MeasurableMul D]
    (ν : Measure D) [SFinite ν] [IsMulLeftInvariant ν] {η : Measure D} [IsFiniteMeasure η]
    (he : η ≤ ν) (q : D →* M) (hq : Measurable q) (hs : Function.Surjective q) :
    IsCompactOperator (blockActionAverage ρ hn hm (η.map q)) := by
  have : IsMulLeftInvariant (ν.map q) := isMulLeftInvariant_map q.toMulHom hq hs
  exact h.average ((Measure.absolutelyContinuous_of_le (Measure.map_mono he hq)).trans
    (absolutelyContinuous_of_isMulLeftInvariant _ _ hμ))

end HasCompactIntegratedAction
end Langlands.KazhdanPatterson
