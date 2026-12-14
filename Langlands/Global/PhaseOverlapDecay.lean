import Langlands.Global.PhaseAmbiguity
import Langlands.Global.PolarGraphBox

/-! # Decay of quadratic integrals from overlap estimates -/

noncomputable section

set_option autoImplicit false

open MeasureTheory MeasureTheory.Measure Module Set

namespace Langlands.Global.WeilSiegel

variable {E Y : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
  [AddCommGroup Y] [MeasurableSpace Y]

/-- A support and decay condition on the overlap, invariant under translation
of the original test. -/
def HasOverlapBound (μ : Measure (E × Y)) (K : AddSubgroup Y) (d : ℕ) (C : ℝ)
    (f : E × Y → ℂ) : Prop :=
  (∀ z : E × Y, z.2 ∉ K → phaseOverlap μ f z = 0) ∧
  (∀ z : E × Y, phaseOverlap μ f z * max 1 ‖z.1‖ ^ d ≤ C)

section Overlap

variable [MeasurableAdd (E × Y)] (μ : Measure (E × Y))
    [μ.IsAddLeftInvariant] (K : AddSubgroup Y)

omit [MeasurableSpace E] [MeasurableSpace Y] [MeasurableAdd (E × Y)] in
private theorem overlap_pointwise (f : E × Y → ℂ) (d : ℕ) {M : ℝ} (a : E)
    (h : ∀ x, ‖f x‖ * max 1 ‖x.1 - a‖ ^ d ≤ M) (x z : E × Y) :
    ‖f x‖ * ‖f (x + z)‖ * max 1 ‖z.1‖ ^ d ≤ (‖f x‖ + ‖f (x + z)‖) * (2 ^ d * M) := by
  have hz : ‖z.1‖ ≤ ‖x.1 - a‖ + ‖(x + z).1 - a‖ := by
    rw [add_comm]
    simpa [Prod.fst_add, sub_sub_sub_cancel_right] using norm_sub_le ((x + z).1 - a) (x.1 - a)
  have hM : 0 ≤ M := le_trans (by positivity) (h x)
  rcases le_total ‖x.1 - a‖ ‖(x + z).1 - a‖ with hl | hl
  · have h' : max 1 ‖z.1‖ ≤ 2 * max 1 ‖(x + z).1 - a‖ := by
      apply max_le <;> linarith [le_max_left (1 : ℝ) ‖(x + z).1 - a‖,
        le_max_right (1 : ℝ) ‖(x + z).1 - a‖]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h' d)
      (by positivity)).trans ?_
    rw [mul_pow]
    calc
      _ = ‖f x‖ * (2 ^ d * (‖f (x + z)‖ * max 1 ‖(x + z).1 - a‖ ^ d)) := by ring
      _ ≤ _ := mul_le_mul (le_add_of_nonneg_right (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (h _) (by positivity)) (by positivity) (by positivity)
  · have h' : max 1 ‖z.1‖ ≤ 2 * max 1 ‖x.1 - a‖ := by
      apply max_le <;> linarith [le_max_left (1 : ℝ) ‖x.1 - a‖, le_max_right (1 : ℝ) ‖x.1 - a‖]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h' d)
      (by positivity)).trans ?_
    rw [mul_pow]
    calc
      _ = ‖f (x + z)‖ * (2 ^ d * (‖f x‖ * max 1 ‖x.1 - a‖ ^ d)) := by ring
      _ ≤ _ := mul_le_mul (le_add_of_nonneg_left (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (h _) (by positivity)) (by positivity) (by positivity)

/-- Decay about any real center gives the same estimate for the overlap. -/
theorem hasOverlapBound_of_decay (f : E × Y → ℂ) (hf : Integrable f μ)
    (d : ℕ) {M : ℝ} (a : E) (hfin : ∀ x, x.2 ∉ K → f x = 0)
    (h : ∀ x, ‖f x‖ * max 1 ‖x.1 - a‖ ^ d ≤ M) :
    HasOverlapBound μ K d (2 * (∫ x, ‖f x‖ ∂μ) * (2 ^ d * M)) f := by
  constructor
  · intro z hz
    unfold phaseOverlap
    apply integral_eq_zero_of_ae
    exact ae_of_all _ fun x => by
      by_cases hx : x.2 ∈ K
      · have hx' : (x + z).2 ∉ K := fun hh => hz (by simpa using K.sub_mem hh hx)
        simp [hfin _ hx']
      · simp [hfin _ hx]
  · intro z
    have hi : Integrable (fun x => ‖f (x + z)‖) μ :=
      (measurePreserving_add_right μ z).integrable_comp_of_integrable hf.norm
    unfold phaseOverlap
    rw [← integral_mul_const]
    refine (integral_mono_of_nonneg (ae_of_all _ fun x => by dsimp; positivity)
      ((hf.norm.add hi).mul_const (2 ^ d * M)) (ae_of_all _ fun x =>
        overlap_pointwise f d a h x z)).trans_eq ?_
    simp only [Pi.add_apply, integral_mul_const, integral_add hf.norm hi, integral_add_right_eq_self (fun x => ‖f x‖),
      two_mul]

end Overlap

open scoped ComplexConjugate

variable [BorelSpace E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace Y] [IsTopologicalAddGroup Y] [BorelSpace Y]
  [LocallyCompactSpace Y] [SecondCountableTopology Y]

/-- The polar graph bound applied to the two envelopes of the ambiguity
function. The real dimension is the exponent for the squared norm. -/
theorem norm_quadratic_integral_sq_le_of_overlap (μ : Measure (E × Y)) [μ.IsAddHaarMeasure]
    (Γ : AddSubgroup (E × Y)) [Countable Γ] {s : Set (E × Y)}
    (hs : IsAddFundamentalDomain Γ s μ) (hvol : μ s = 1)
    (b : (E × Y) → (E × Y) → Circle)
    (hb : ∀ x y z, b x (y + z) = b x y * b x z)
    (hb' : ∀ x y z, b (x + y) z = b x z * b y z)
    (hm : Measurable fun p : (E × Y) × (E × Y) => (b p.1 p.2 : ℂ))
    (q : (E × Y) → Circle) (T : E →ₗ[ℝ] E) (V : Y →+ Y) (hV : Measurable V)
    (hq : ∀ x z, q (x + z) = q x * q z * b x (T z.1, V z.2))
    (hqm : Measurable fun x => (q x : ℂ)) (f : E × Y → ℂ)
    (hfm : Measurable f) (hf : Integrable f μ)
    (hFm : Measurable (phaseFourier μ b f)) (hF : Integrable (phaseFourier μ b f) μ)
    (hinv : ∀ x, (∫ y, phaseFourier μ b f y * conj (b x y : ℂ) ∂μ) = f x)
    (K L : AddSubgroup Y) (hK : MeasurableSet (K : Set Y)) (hL : MeasurableSet (L : Set Y))
    {H C : ℝ} (hH : 0 < H) (hC : 0 ≤ C)
    (ho : HasOverlapBound μ K (finrank ℝ E + 1) C f)
    (ho' : HasOverlapBound μ L (finrank ℝ E + 1) C (phaseFourier μ b f))
    (hgap : ∀ γ ∈ Γ, γ.2 ∈ K → V γ.2 ∈ L → ‖γ.1‖ ≤ H → ‖T γ.1‖ ≤ H → γ = 0) :
    ‖∫ x, f x * (((q x)⁻¹ : Circle) : ℂ) ∂μ‖ ^ 2 ≤ 2 * C * (4 / H) ^ finrank ℝ E := by
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  let W := fun z : E × Y => (T z.1, V z.2)
  obtain ⟨hi, hle⟩ := norm_quadratic_integral_sq_le μ b f q W hq hqm hfm hf
  have h₁ (z) := norm_phaseAmbiguity_le μ b f z (W z)
  have h₂ (z) := norm_phaseAmbiguity_le_fourier μ b f hb hb' hm hfm hf hFm hF hinv z (W z)
  refine hle.trans (integral_le_of_polarGraphBox μ Γ hs hvol T (K ⊓ L.comap V)
    (hK.inter (hL.preimage hV)) hH hC (fun γ hγ h => hgap γ hγ h.1 h.2) _ hi
    (fun z => norm_nonneg _) ?_ ?_)
  · intro z hz
    apply le_antisymm _ (norm_nonneg _)
    by_cases hz' : z.2 ∈ K
    · exact (h₂ z).trans_eq (ho'.1 _ fun h => hz ⟨hz', h⟩)
    · exact (h₁ z).trans_eq (ho.1 _ hz')
  · intro z
    rcases le_total ‖z.1‖ ‖T z.1‖ with h | h
    · rw [max_eq_right h]
      exact (mul_le_mul_of_nonneg_right (h₂ z) (by positivity)).trans (ho'.2 (W z))
    · rw [max_eq_left h]
      exact (mul_le_mul_of_nonneg_right (h₁ z) (by positivity)).trans (ho.2 z)

end Langlands.Global.WeilSiegel
