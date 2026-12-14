import Langlands.Global.SchwartzFamilyMajorant
import Langlands.Global.PhaseWignerMarginal

/-! # Rapid decay and compact support under marginal bounds -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Set

namespace Langlands.Global.WeilSiegel

variable {E H ι : Type*} [NormedAddCommGroup E] [TopologicalSpace H]

/-- Rapid decay at the real positions and common compact support in the
other coordinate. Arbitrary indices allow repetitions of a position. -/
def HasSplitDecay (p : ι → E) (q : ι → H) (f : ι → ℂ) : Prop :=
  (∃ K : Set H, IsCompact K ∧ ∀ i, f i ≠ 0 → q i ∈ K) ∧
  ∀ k : ℕ, ∃ M : ℝ, ∀ i, (1 + ‖p i‖) ^ k * ‖f i‖ ≤ M

variable {p : ι → E} {q : ι → H} {f : ι → ℂ}

/-- Transport along a family of maps with a common inverse growth bound
and uniformly compact inverse images on the support. -/
theorem HasSplitDecay.pullback {E' H' ι' : Type*} [NormedAddCommGroup E'] [TopologicalSpace H']
    (h : HasSplitDecay p q f) (s : ι' → ι) (p' : ι' → E') (q' : ι' → H') (g : ι' → ℂ)
    (hs : ∀ K : Set H, IsCompact K → ∃ K' : Set H', IsCompact K' ∧ ∀ i, q (s i) ∈ K → q' i ∈ K')
    (hg : ∀ i, ‖g i‖ ≤ ‖f (s i)‖) (C : ℝ) (hC : 1 ≤ C)
    (hp : ∀ i, ‖p' i‖ ≤ C * ‖p (s i)‖) : HasSplitDecay p' q' g := by
  constructor
  · obtain ⟨K, hK, hf⟩ := h.1
    obtain ⟨K', hK', hq⟩ := hs K hK
    exact ⟨K', hK', fun i hi => hq i (hf _ (norm_pos_iff.mp
      ((norm_pos_iff.mpr hi).trans_le (hg i))))⟩
  intro k
  obtain ⟨M, hM⟩ := h.2 k
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  refine ⟨C ^ k * M, fun i => ?_⟩
  have he : 1 + ‖p' i‖ ≤ C * (1 + ‖p (s i)‖) := by
    rw [mul_add, mul_one]
    exact add_le_add hC (hp i)
  calc
    _ ≤ (C * (1 + ‖p (s i)‖)) ^ k * ‖f (s i)‖ := by gcongr; exact hg i
    _ ≤ _ := by
      rw [mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hM _) (by positivity)

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem HasSplitDecay.majorant (h : HasSplitDecay p q f) :
    ∃ (K : Set H) (φ : SchwartzMap E ℂ), IsCompact K ∧
      (∀ i, f i ≠ 0 → q i ∈ K) ∧ ∀ i, ‖f i‖ ≤ ‖φ (p i)‖ := by
  obtain ⟨K,hK,hs⟩ := h.1
  obtain ⟨φ,hφ⟩ := exists_schwartz_majorant_of_decay p f h.2
  exact ⟨K,φ,hK,hs,hφ⟩

variable {D J : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [TopologicalSpace J] [MeasurableSpace D] [MeasurableSpace J]

/-- Every Schwartz magnitude over a compact set of finite coordinates admits
an integrable nonnegative majorant. -/
def HasSplitMajorants (μ : Measure (D × J)) : Prop :=
  ∀ K : Set J, IsCompact K → ∀ φ : SchwartzMap D ℂ, ∃ w : D × J → ℝ,
    Integrable w μ ∧ ∀ z, 0 ≤ w z ∧ (z.2 ∈ K → ‖φ z.1‖ ≤ w z)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A square bound by an integral of a jointly rapidly decreasing family
implies uniform rapid decay in the remaining variable. -/
theorem HasSplitDecay.of_marginal {μ : Measure (D × J)} (hμ : HasSplitMajorants μ)
    (g : ι → D × J → ℂ)
    (h : HasSplitDecay (fun t : ι × (D × J) => (p t.1, t.2.1))
      (fun t => (q t.1, t.2.2)) (fun t => g t.1 t.2))
    (hf : ∀ i, HasSquareIntegralBound μ (f i) (g i)) : HasSplitDecay p q f := by
  obtain ⟨K,hK,hg⟩ := h.1
  constructor
  · refine ⟨Prod.fst '' K, hK.image continuous_fst, fun i hi => ?_⟩
    by_contra hn
    have he (z : D × J) : g i z = 0 := by
      by_contra hz
      exact hn ⟨_,hg (i,z) hz,rfl⟩
    have hb := (hf i).2
    simp only [he, norm_zero, integral_zero] at hb
    exact (not_lt.mpr hb) (pow_pos (norm_pos_iff.mpr hi) _)
  intro k
  let a := fun i => ((1 + ‖p i‖) ^ k) ^ 2
  let u := fun t : ι × (D × J) => a t.1 • g t.1 t.2
  have hu (t : ι × (D × J)) : ‖u t‖ = a t.1 * ‖g t.1 t.2‖ := by
    unfold u
    rw [norm_smul, Real.norm_of_nonneg (by unfold a; positivity : 0 ≤ a t.1)]
  have hd : ∀ l : ℕ, ∃ M : ℝ, ∀ t : ι × (D × J), (1 + ‖t.2.1‖) ^ l * ‖u t‖ ≤ M := by
    intro l
    obtain ⟨M,hM⟩ := h.2 (l + k * 2)
    refine ⟨M, fun t => le_trans ?_ (hM t)⟩
    rw [hu, ← mul_assoc, pow_add, pow_mul]
    unfold a
    gcongr
    · exact norm_snd_le (p t.1,t.2.1)
    · exact norm_fst_le (p t.1,t.2.1)
  obtain ⟨φ,hφ⟩ := exists_schwartz_majorant_of_decay (fun t => t.2.1) u hd
  obtain ⟨w, hw, hw'⟩ := hμ _ (hK.image continuous_snd) φ
  refine ⟨Real.sqrt (∫ z, w z ∂μ), fun i => Real.le_sqrt_of_sq_le ?_⟩
  rw [mul_pow]
  refine le_trans (mul_le_mul_of_nonneg_left (hf i).2 (by positivity)) ?_
  rw [← integral_const_mul]
  refine integral_mono ((hf i).1.const_mul (a i)) hw (fun z => ?_)
  by_cases hz : g i z = 0
  · simpa only [hz, norm_zero, mul_zero] using (hw' z).1
  · exact (hu (i,z)).symm.le.trans ((hφ (i,z)).trans ((hw' z).2 ⟨_,hg (i,z) hz,rfl⟩))

end Langlands.Global.WeilSiegel
