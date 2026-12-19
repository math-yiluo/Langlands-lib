import Langlands.Analysis.TracePairingBound
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Convergence of smoothed spectral trace integrals -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open MeasureTheory Filter
open scoped InnerProductSpace Topology

namespace Langlands.KazhdanPatterson
open Langlands.Analysis.OperatorIdeals

variable {J : Type*} {E : J → Type*} [∀ i, MeasurableSpace (E i)]
  {H : J → Type*} [∀ i, NormedAddCommGroup (H i)]
  [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)]

/-- Trace-class and absolute integral estimates for the empty word in
a family of compact models. Each label has a fixed Hilbert space. -/
def KPTraceSummable (μ : ∀ i, Measure (E i)) (T : ∀ i, E i → H i →L[ℂ] H i) : Prop :=
  (∀ i, ∀ᵐ x ∂μ i, IsTraceClass (T i x)) ∧
  (∀ i, Integrable (fun x => operatorTrace (T i x)) (μ i)) ∧
  Summable fun i => ∫ x, ‖operatorTrace (T i x)‖ ∂μ i

namespace KPTraceSummable

/-- Weak measurability of an operator family allows a strongly measurable
vector in the input slot of its matrix coefficients. -/
theorem coefficient {X V : Type*} [MeasurableSpace X] {ν : Measure X}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {B : X → V →L[ℂ] V} (hB : ∀ y z, AEStronglyMeasurable (fun x => ⟪y,B x z⟫_ℂ) ν)
    {g : X → V} (hg : AEStronglyMeasurable g ν) (y : V) :
    AEStronglyMeasurable (fun x => ⟪y,B x (g x)⟫_ℂ) ν := by
  classical
  have hs (s : SimpleFunc X V) : AEStronglyMeasurable (fun x => ⟪y,B x (s x)⟫_ℂ) ν := by
    have he (x : X) : ⟪y,B x (s x)⟫_ℂ = ∑ z ∈ s.range,
        (s ⁻¹' {z}).indicator (fun t => ⟪y,B t z⟫_ℂ) x := by
      rw [Finset.sum_eq_single (s x)]
      · simp
      · intro z _ hz
        simp [Set.indicator, Ne.symm hz]
      · intro hn
        exact (hn (s.mem_range_self x)).elim
    simp_rw [he]
    exact Finset.aestronglyMeasurable_fun_sum _ fun z _ =>
      (hB y z).indicator (s.measurableSet_fiber z)
  refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun n x =>
    ⟪y,B x (hg.stronglyMeasurable_mk.approx n x)⟫_ℂ) (fun _ => hs _) ?_
  filter_upwards [hg.ae_eq_mk] with x hx
  rw [hx]
  exact tendsto_const_nhds.inner ((B x).continuous.continuousAt.tendsto.comp
    (hg.stronglyMeasurable_mk.tendsto_approx x))

variable [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
  [∀ i, FiniteDimensional ℝ (E i)] [∀ i, BorelSpace (E i)]
  (μ : ∀ i, Measure (E i)) [∀ i, (μ i).IsAddHaarMeasure]
  (S : ∀ i, H i →L[ℂ] H i) {c : J → ℝ}

/-- A fixed smoothing factor per label suffices when the remaining
operator has integrable power decay and summable weighted constants. -/
theorem of_smoothing (T : ∀ i, E i → H i →L[ℂ] H i)
    (hS : ∀ i, HasTracePairingBound (S i) (c i))
    (hm : ∀ i y z, AEStronglyMeasurable (fun x => ⟪y,T i x z⟫_ℂ) (μ i))
    (a s : J → ℝ) (hs : ∀ i, (Module.finrank ℝ (E i) : ℝ) < s i)
    (hb : ∀ i, ∀ᵐ x ∂μ i, ‖T i x‖ ≤ a i * (1 + ‖x‖) ^ (-s i))
    (ha : Summable fun i => (a i * c i) * ∫ x, (1 + ‖x‖) ^ (-s i) ∂μ i) :
    KPTraceSummable μ (fun i x => T i x ∘L S i) := by
  have hi (i : J) : Integrable (fun x => (a i * c i) * (1 + ‖x‖) ^ (-s i)) (μ i) :=
    (integrable_one_add_norm (μ := μ i) (hs i)).const_mul _
  have he (i : J) : ∀ᵐ x ∂μ i, ‖operatorTrace (T i x ∘L S i)‖ ≤
      (a i * c i) * (1 + ‖x‖) ^ (-s i) := by
    filter_upwards [hb i] with x hx
    apply ((hS i).2.2 (T i x)).trans
    rw [mul_right_comm (a i)]
    exact mul_le_mul_of_nonneg_right hx (hS i).2.1
  have hd (i : J) : Integrable (fun x => operatorTrace (T i x ∘L S i)) (μ i) := by
    apply (hi i).mono' ((hS i).1.aestronglyMeasurable_trace_comp (hm i))
    exact he i
  refine ⟨fun i => Eventually.of_forall fun x => isTraceClass_postcomp _ _ (hS i).1, hd, ?_⟩
  refine Summable.of_nonneg_of_le (fun i => integral_nonneg fun _ => norm_nonneg _) (fun i => ?_) ha
  rw [← integral_const_mul]
  exact integral_mono_ae (hd i).norm (hi i) (he i)

/-- Polynomial growth of the intertwining family may be absorbed by the
decay of the smoothed input, leaving a power greater than the dimension. -/
theorem of_product (B D : ∀ i, E i → H i →L[ℂ] H i)
    (hS : ∀ i, HasTracePairingBound (S i) (c i))
    (hB : ∀ i y z, AEStronglyMeasurable (fun x => ⟪y,B i x z⟫_ℂ) (μ i))
    (hD : ∀ i z, AEStronglyMeasurable (fun x => D i x z) (μ i))
    (b d p q : J → ℝ) (hs : ∀ i, (Module.finrank ℝ (E i) : ℝ) < q i - p i)
    (hb : ∀ i, ∀ᵐ x ∂μ i, ‖B i x‖ ≤ b i * (1 + ‖x‖) ^ p i)
    (hd : ∀ i, ∀ᵐ x ∂μ i, ‖D i x‖ ≤ d i * (1 + ‖x‖) ^ (-q i))
    (ha : Summable fun i => (b i * d i * c i) * ∫ x, (1 + ‖x‖) ^ (-(q i - p i)) ∂μ i) :
    KPTraceSummable μ (fun i x => B i x ∘L D i x ∘L S i) := by
  refine of_smoothing μ S (fun i x => B i x ∘L D i x) hS
    (fun i y z => coefficient (hB i) (hD i z) y) (fun i => b i * d i) (fun i => q i - p i) hs ?_ ha
  intro i
  filter_upwards [hb i, hd i] with x hx hy
  apply ((B i x).opNorm_comp_le (D i x)).trans
  refine (mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx)).trans_eq ?_
  rw [mul_mul_mul_comm, ← Real.rpow_add (by positivity : 0 < 1 + ‖x‖)]
  ring_nf

end KPTraceSummable
end Langlands.KazhdanPatterson
