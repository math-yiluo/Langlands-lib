import Langlands.Covering.KazhdanPatterson.KPSmoothedTraceSeries
import Langlands.Analysis.OperatorTraceOrthogonalCompression

/-! # Summable trace estimates from a single smoothing operator -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
open MeasureTheory Filter
open scoped InnerProductSpace

namespace Langlands.KazhdanPatterson
open Langlands.Analysis.OperatorIdeals

variable {J : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (W : J → Submodule ℂ H) [∀ i, CompleteSpace (W i)]
  (ho : Pairwise fun i j => W i ⟂ W j)

namespace KPTraceSummable

include ho in
omit [CompleteSpace H] in
private theorem bessel (x : H) (s : Finset J) :
    ∑ i ∈ s, ‖(W i).orthogonalProjectionOnto x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  let y := ∑ i ∈ s, (W i).starProjection x
  have he : ‖y‖ ^ 2 = ∑ i ∈ s, ‖(W i).orthogonalProjectionOnto x‖ ^ 2 :=
    (orthogonalFamily_iff_pairwise.mpr ho).norm_sum (fun i => (W i).orthogonalProjectionOnto x) s
  have hy : (⟪y,x⟫_ℂ).re = ‖y‖ ^ 2 := by
    rw [he, show y = _ from rfl, sum_inner, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ => (W i).re_inner_starProjection_eq_normSq x
  rw [← he]
  have h := sq_nonneg ‖y - x‖
  rw [norm_sub_sq (𝕜 := ℂ)] at h
  change 0 ≤ ‖y‖ ^ 2 - 2 * (⟪y,x⟫_ℂ).re + ‖x‖ ^ 2 at h
  linarith

include ho in
omit [CompleteSpace H] in
private theorem projected_squares {ι : Type*} (b : HilbertBasis ι ℂ H)
    (X : H →L[ℂ] H) (hX : IsHilbertSchmidt X) :
    Summable fun i => hilbertSchmidtNormIn b ((W i).orthogonalProjectionOnto ∘L X) ^ 2 := by
  have hs : Summable fun j => ‖X (b j)‖ ^ 2 := by
    obtain ⟨κ,d,hd⟩ := hX
    exact (hilbertSchmidtBasisIndependence H H κ ι X d b).1.mp hd
  let f (i : J) (j : ι) := ‖(W i).orthogonalProjectionOnto (X (b j))‖ ^ 2
  have hf (i : J) : Summable (f i) := by
    refine Summable.of_nonneg_of_le (fun j => sq_nonneg _) (fun j => ?_) hs
    simpa only [Finset.sum_singleton] using bessel W ho (X (b j)) {i}
  have he (i : J) : hilbertSchmidtNormIn b ((W i).orthogonalProjectionOnto ∘L X) ^ 2 =
      ∑' j, f i j := Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)
  simp_rw [he]
  apply summable_of_sum_le (c := ∑' j, ‖X (b j)‖ ^ 2) (fun i => tsum_nonneg fun j => sq_nonneg _)
  intro s
  have hsum : HasSum (fun j => ∑ i ∈ s, f i j) (∑ i ∈ s, ∑' j, f i j) :=
    hasSum_sum fun i _ => (hf i).hasSum
  rw [← hsum.tsum_eq]
  exact hsum.summable.tsum_le_tsum (fun j => bessel W ho (X (b j)) s) hs

include ho in
/-- Compressing a single trace-class operator to an orthogonal family
produces summable pairing bounds, uniformly for all bounded multipliers. -/
theorem compression_bounds (S : H →L[ℂ] H) (hS : IsTraceClass S) :
    ∃ c : J → ℝ, Summable c ∧ ∀ i, HasTracePairingBound (orthogonalCompression (W i) S) (c i) := by
  obtain ⟨X,Y,hX,hY,rfl⟩ := traceClassFactorization H S hS
  obtain ⟨ι,b,_⟩ := exists_hilbertBasis ℂ H
  have hZ := isHilbertSchmidt_adjoint Y hY
  let p (i : J) := (W i).orthogonalProjectionOnto
  let a (i : J) := hilbertSchmidtNormIn b (p i ∘L X)
  let d (i : J) := hilbertSchmidtNormIn b (p i ∘L Y.adjoint)
  have ha : Summable fun i => a i ^ 2 := projected_squares W ho b X hX
  have hd : Summable fun i => d i ^ 2 := projected_squares W ho b Y.adjoint hZ
  refine ⟨fun i => a i * d i, ?_, fun i => ?_⟩
  · refine Summable.of_nonneg_of_le (fun i => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (fun i => ?_) (ha.add hd)
    nlinarith [sq_nonneg (a i - d i),sq_nonneg (a i),sq_nonneg (d i)]
  · have h := HasTracePairingBound.of_hilbertSchmidt b _ _ (isHilbertSchmidt_postcomp X (p i) hX)
      (isHilbertSchmidt_postcomp Y.adjoint (p i) hZ)
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
      show (p i).adjoint = (W i).subtypeL from (W i).adjoint_orthogonalProjectionOnto] at h
    exact h

end KPTraceSummable

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  (μ : Measure E)

/-- A common trace-class smoothing operator and a family of operators
with uniform power decay on the individual subspaces. -/
structure KPCompressedSmoothing where
  S : H →L[ℂ] H
  traceClass : IsTraceClass S
  D : ∀ i, E → W i →L[ℂ] W i
  measurable : ∀ i z, AEStronglyMeasurable (fun x => D i x z) μ
  d : ℝ
  q : ℝ
  decay : ∀ i, ∀ᵐ x ∂μ, ‖D i x‖ ≤ d * (1 + ‖x‖) ^ (-q)

namespace KPCompressedSmoothing

variable {W μ} (A : KPCompressedSmoothing W μ)

/-- The test operator on the individual compact model. -/
def input (i : J) (x : E) : W i →L[ℂ] W i :=
  A.D i x ∘L orthogonalCompression (W i) A.S

include ho in
/-- No summability hypothesis on the set of labels is required. -/
theorem traceSummable [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure]
    (B : ∀ i, E → W i →L[ℂ] W i)
    (hB : ∀ i y z, AEStronglyMeasurable (fun x => ⟪y,B i x z⟫_ℂ) μ)
    (b p : ℝ) (hb : ∀ i, ∀ᵐ x ∂μ, ‖B i x‖ ≤ b * (1 + ‖x‖) ^ p)
    (hs : (Module.finrank ℝ E : ℝ) < A.q - p) :
    KPTraceSummable (J := J) (E := fun _ => E) (H := fun i => W i) (fun _ => μ)
      (fun i x => B i x ∘L A.input i x) := by
  obtain ⟨c,hc,hS⟩ := KPTraceSummable.compression_bounds W ho A.S A.traceClass
  exact KPTraceSummable.of_product (E := fun _ => E) (H := fun i => W i) (fun _ => μ)
    (fun i => orthogonalCompression (W i) A.S) B A.D hS hB A.measurable
    (fun _ => b) (fun _ => A.d) (fun _ => p) (fun _ => A.q) (fun _ => hs) hb A.decay
    ((hc.mul_left (b * A.d)).mul_right _)

end KPCompressedSmoothing
end Langlands.KazhdanPatterson
