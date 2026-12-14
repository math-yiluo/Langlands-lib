import Langlands.Global.WignerDecay

/-! # Joint Wigner estimates from two reflected overlap bounds -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 850000

open MeasureTheory MeasureTheory.Measure Set
open scoped ComplexConjugate

namespace Langlands.Global.WeilSiegel

/-- The convolution of a magnitude with itself. -/
def reflectedOverlap {X : Type*} [AddCommGroup X] [MeasurableSpace X] (μ : Measure X)
    (f : X → ℂ) (z : X) : ℝ := ∫ x, ‖f x‖ * ‖f (z - x)‖ ∂μ

variable {E H ι : Type*} [NormedAddCommGroup E] [AddCommGroup H] [TopologicalSpace H]
    [MeasurableSpace E] [MeasurableSpace H] {μ : Measure (E × H)} {f : ι → E × H → ℂ}

/-- The finite support is contained in the sum of two copies of the original
compact set. -/
theorem HasTestDecay.reflectedOverlap_support [ContinuousAdd H] (h : HasTestDecay f)
    (μ : Measure (E × H)) : ∃ K : Set H, IsCompact K ∧
      ∀ i z, 0 < reflectedOverlap μ (f i) z → z.2 ∈ K := by
  obtain ⟨K,hK,hs⟩ := h.1
  refine ⟨(fun t : H × H => t.1 + t.2) '' (K ×ˢ K), (hK.prod hK).image (by fun_prop), ?_⟩
  intro i z hz
  by_contra hn
  have he (x : E × H) : ‖f i x‖ * ‖f i (z - x)‖ = 0 := by
    by_cases hx : f i x = 0
    · simp [hx]
    by_cases hy : f i (z - x) = 0
    · simp [hy]
    exact (hn ⟨(x.2,(z - x).2),⟨hs (i,x) hx,hs (i,z-x) hy⟩,by simp⟩).elim
  simp [reflectedOverlap, he] at hz

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Uniform integrable majorants persist after weighting the tests by any
fixed power of one plus the real norm. -/
theorem HasTestDecay.weighted_majorant (h : HasTestDecay f) (hμ : HasSplitMajorants μ)
    (k : ℕ) : ∃ w : E × H → ℝ, Integrable w μ ∧ ∀ i x, (1 + ‖x.1‖) ^ k * ‖f i x‖ ≤ w x := by
  let u := fun t : ι × (E × H) => (1 + ‖t.2.1‖) ^ k • f t.1 t.2
  have hu (t : ι × (E × H)) : ‖u t‖ = (1 + ‖t.2.1‖) ^ k * ‖f t.1 t.2‖ := by
    simp only [u, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (1 + ‖t.2.1‖) ^ k)]
  have hd : ∀ l : ℕ, ∃ M : ℝ, ∀ t : ι × (E × H), (1 + ‖t.2.1‖) ^ l * ‖u t‖ ≤ M := by
    intro l
    obtain ⟨M,hM⟩ := h.2 (l+k)
    refine ⟨M, fun t => ?_⟩
    rw [hu, ← mul_assoc, ← pow_add]
    exact hM t
  obtain ⟨φ,hφ⟩ := exists_schwartz_majorant_of_decay (fun t => t.2.1) u hd
  obtain ⟨K,hK,hs⟩ := h.1
  obtain ⟨w, hw, hw'⟩ := hμ K hK φ
  refine ⟨w, hw, fun i x => ?_⟩
  by_cases hx : f i x = 0
  · simpa only [hx, norm_zero, mul_zero] using (hw' x).1
  · exact (hu (i,x)).symm.le.trans ((hφ (i,x)).trans ((hw' x).2 (hs (i,x) hx)))

theorem HasTestDecay.reflectedOverlap_bound (h : HasTestDecay f) (hμ : HasSplitMajorants μ)
    (k : ℕ) : ∃ M : ℝ, ∀ i z, (1 + ‖z.1‖) ^ k * reflectedOverlap μ (f i) z ≤ M := by
  obtain ⟨w, hw, hw'⟩ := h.weighted_majorant hμ k
  obtain ⟨M,hM⟩ := h.2 k
  refine ⟨∫ x, w x * M ∂μ, fun i z => ?_⟩
  rw [reflectedOverlap, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun x => ?_) (hw.mul_const M) (ae_of_all _ fun x => ?_)
  · dsimp
    positivity
  · have hz : 1 + ‖z.1‖ ≤ (1 + ‖x.1‖) * (1 + ‖(z - x).1‖) := by
      have he := norm_add_le x.1 (z.1 - x.1)
      rw [add_sub_cancel] at he
      simp only [Prod.fst_sub]
      nlinarith [mul_nonneg (norm_nonneg x.1) (norm_nonneg (z.1 - x.1))]
    calc
      _ ≤ ((1 + ‖x.1‖) * (1 + ‖(z - x).1‖)) ^ k * (‖f i x‖ * ‖f i (z - x)‖) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hz k) (by positivity)
      _ ≤ w x * M := by
        rw [mul_pow, mul_mul_mul_comm]
        exact mul_le_mul (hw' i x) (hM (i,z-x)) (by positivity)
          ((show 0 ≤ (1 + ‖x.1‖) ^ k * ‖f i x‖ by positivity).trans (hw' i x))

variable [IsTopologicalAddGroup H] [MeasurableAdd₂ (E × H)] [MeasurableNeg (E × H)]
    [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant] {b : E × H → E × H → Circle}

/-- Simultaneous decay of the tests and their transforms gives joint Wigner
decay when Fourier inversion holds on the family. -/
theorem HasTestDecay.wigner (h : HasTestDecay f) (hμ : HasSplitMajorants μ)
    (hb : ∀ x y z, b x (y + z) = b x y * b x z) (hs : ∀ x y, b x y = b y x)
    (hm : Measurable fun p : (E × H) × (E × H) => (b p.1 p.2 : ℂ))
    (hfm : ∀ i, Measurable (f i)) (hf : ∀ i, Integrable (f i) μ)
    (hFm : ∀ i, Measurable (phaseFourier μ b (f i))) (hF : ∀ i, Integrable (phaseFourier μ b (f i)) μ)
    (hinv : ∀ i x, (∫ y, phaseFourier μ b (f i) y * conj (b x y : ℂ) ∂μ) = f i x)
    (h' : HasTestDecay (fun i => phaseFourier μ b (f i))) : HasWignerDecay μ b f := by
  have hu i := norm_phaseWigner_le_fourier μ b _ hb hs hm (hfm i) (hf i) (hFm i) (hF i) (hinv i)
  constructor
  · obtain ⟨K,hK,hk⟩ := h.reflectedOverlap_support μ
    obtain ⟨L,hL,hl⟩ := h'.reflectedOverlap_support μ
    refine ⟨K ×ˢ (Neg.neg '' L), hK.prod (hL.image continuous_neg), ?_⟩
    rintro ⟨i,x,y⟩ hi
    have hp := norm_pos_iff.mpr hi
    exact ⟨hk i x (hp.trans_le (norm_phaseWigner_le μ b _ x y)),
      ⟨_, hl i (-y) (hp.trans_le (hu i x y)), by simp⟩⟩
  intro k
  obtain ⟨M,hM⟩ := h.reflectedOverlap_bound hμ k
  obtain ⟨N,hN⟩ := h'.reflectedOverlap_bound hμ k
  refine ⟨max M N, ?_⟩
  rintro ⟨i,x,y⟩
  simp only [Prod.norm_def]
  rcases le_total ‖x.1‖ ‖y.1‖ with hxy | hyx
  · rw [max_eq_right hxy]
    have he := hN i (-y)
    rw [Prod.fst_neg,norm_neg] at he
    exact le_max_of_le_right ((mul_le_mul_of_nonneg_left (hu i x y) (by positivity)).trans he)
  · rw [max_eq_left hyx]
    exact le_max_of_le_left ((mul_le_mul_of_nonneg_left (norm_phaseWigner_le μ b _ x y)
      (by positivity)).trans (hM i x))

end Langlands.Global.WeilSiegel
