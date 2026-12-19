import Langlands.Covering.KazhdanPatterson.KPCompressedTraceSeries
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-! # Trace estimates for Fourier transforms of smooth operator fields -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
open MeasureTheory Filter
open scoped InnerProductSpace FourierTransform ContDiff

namespace Langlands.KazhdanPatterson
open Langlands.Analysis.OperatorIdeals

variable {J : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (W : J → Submodule ℂ H) [∀ i, CompleteSpace (W i)]
  (ho : Pairwise fun i j => W i ⟂ W j)

namespace KPCompressedSmoothing

omit [CompleteSpace H] in
theorem norm_compression_le (U : Submodule ℂ H) [CompleteSpace U] (T : H →L[ℂ] H) :
    ‖orthogonalCompression U T‖ ≤ ‖T‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun z => ?_
  exact (U.norm_orthogonalProjectionOnto_apply_le (T z)).trans (T.le_opNorm z)

section Schwartz
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E)

/-- Restrict a Schwartz field and a trace-class operator separately to each subspace.
The order of decay can be chosen independently of all the subspaces. -/
def of_schwartz (S : H →L[ℂ] H) (hS : IsTraceClass S)
    (f : SchwartzMap E (H →L[ℂ] H)) (q : ℕ) : KPCompressedSmoothing W μ where
  S := S
  traceClass := hS
  D i x := orthogonalCompression (W i) (f x)
  measurable i z := by
    have hc : Continuous (fun x => (W i).orthogonalProjectionOnto (f x z)) :=
      (W i).orthogonalProjectionOnto.continuous.comp
        (f.continuous.clm_apply continuous_const)
    exact hc.aestronglyMeasurable
  d := 2 ^ q * ((Finset.Iic (q, 0)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) f)
  q := q
  decay i := by
    refine Eventually.of_forall fun x => (norm_compression_le (W i) (f x)).trans ?_
    rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity),
      Real.rpow_natCast, mul_comm]
    simpa using SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
      (m := (q, 0)) (k := q) (n := 0) le_rfl le_rfl f x

include ho in
/-- Rapid decay absorbs any fixed polynomial growth exponent. -/
theorem traceSummable_schwartz [μ.IsAddHaarMeasure]
    (S : H →L[ℂ] H) (hS : IsTraceClass S) (f : SchwartzMap E (H →L[ℂ] H))
    (B : ∀ i, E → W i →L[ℂ] W i)
    (hB : ∀ i y z, AEStronglyMeasurable (fun x => ⟪y,B i x z⟫_ℂ) μ)
    (b p : ℝ) (hb : ∀ i, ∀ᵐ x ∂μ, ‖B i x‖ ≤ b * (1 + ‖x‖) ^ p) :
    KPTraceSummable (J := J) (E := fun _ => E) (H := fun i => W i) (fun _ => μ)
      (fun i x => B i x ∘L (orthogonalCompression (W i) (f x) ∘L
        orthogonalCompression (W i) S)) := by
  obtain ⟨q,hq⟩ := exists_nat_gt ((Module.finrank ℝ E : ℝ) + p)
  exact (of_schwartz W μ S hS f q).traceSummable ho B hB b p hb (lt_sub_iff_add_lt.mpr hq)
end Schwartz

include ho in
/-- Fourier transformation of a compactly supported smooth operator field gives a
trace-summable family after smoothing and multiplication by the growing factors. -/
theorem traceSummable_fourier {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (S : H →L[ℂ] H) (hS : IsTraceClass S) (f : E → H →L[ℂ] H)
    (hc : HasCompactSupport f) (hf : ContDiff ℝ ∞ f)
    (B : ∀ i, E → W i →L[ℂ] W i)
    (hB : ∀ i y z, AEStronglyMeasurable (fun x => ⟪y,B i x z⟫_ℂ) μ)
    (b p : ℝ) (hb : ∀ i, ∀ᵐ x ∂μ, ‖B i x‖ ≤ b * (1 + ‖x‖) ^ p) :
    KPTraceSummable (J := J) (E := fun _ => E) (H := fun i => W i) (fun _ => μ)
      (fun i x => B i x ∘L (orthogonalCompression (W i) (𝓕 f x) ∘L
        orthogonalCompression (W i) S)) :=
by
  let g : SchwartzMap E (H →L[ℂ] H) := hc.toSchwartzMap hf
  let G : SchwartzMap E (H →L[ℂ] H) := 𝓕 g
  have h : (𝓕 f : E → H →L[ℂ] H) = ⇑G := (SchwartzMap.fourier_coe g).symm
  rw [h]
  exact traceSummable_schwartz W ho μ S hS G B hB b p hb

end KPCompressedSmoothing
end Langlands.KazhdanPatterson
