import Langlands.Stabilization.Ordinary.Spectral.OrbitGrowth
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import Mathlib.MeasureTheory.Group.Measure

/-! # Volume and energy estimates for shifted tests -/

noncomputable section
set_option autoImplicit false

open MeasureTheory
open scoped Classical Pointwise ENNReal

namespace Langlands.Stabilization.Ordinary.Spectral.DiscretePowers

section Volume

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [MeasurableSpace H] [BorelSpace H] (m : Measure H)
  [IsFiniteMeasureOnCompacts m] [Measure.IsMulLeftInvariant m]

/-- The rate is independent of the trailing compact set. -/
theorem volume_rate {K : Set H} (hK : IsCompact K) (hi : (interior K).Nonempty) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ L : Set H, IsCompact L → ∀ n : ℕ,
      m.real (K ^ (n+1) * L) ≤ m.real (K * L) * A ^ n := by
  obtain ⟨t, ht⟩ := compact_covered_by_mul_left_translates (hK.mul hK) hi
  refine ⟨t.card, by positivity, fun L hL n => ?_⟩
  have he : m (K ^ (n+1) * L) ≤ m (K * L) * (t.card : ℝ≥0∞) ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hs : K ^ (n+1+1) * L ⊆ ⋃ g ∈ t, (g * ·) ⁻¹' (K ^ (n+1) * L) := by
        rw [pow_succ' K (n+1), pow_succ' K n, ← mul_assoc K K]
        rintro _ ⟨_, ⟨a, ha, b, hb, rfl⟩, d, hd, rfl⟩
        obtain ⟨g, hg, hga⟩ := Set.mem_iUnion₂.mp (ht ha)
        refine Set.mem_iUnion₂.mpr ⟨g, hg, ?_⟩
        change g * (a * b * d) ∈ K * K ^ n * L
        rw [← mul_assoc, ← mul_assoc]
        exact Set.mul_mem_mul (Set.mul_mem_mul hga hb) hd
      calc
        _ ≤ _ := measure_mono hs
        _ ≤ ∑ g ∈ t, m ((g * ·) ⁻¹' (K ^ (n+1) * L)) := measure_biUnion_finset_le _ _
        _ = (t.card : ℝ≥0∞) * m (K ^ (n+1) * L) := by simp
        _ ≤ (t.card : ℝ≥0∞) * (m (K * L) * t.card ^ n) := mul_le_mul_right ih _
        _ = _ := by rw [pow_succ, mul_comm (t.card : ℝ≥0∞), mul_assoc]
  have hf : m (K * L) ≠ ∞ := (hK.mul hL).measure_lt_top.ne
  simpa [measureReal_def] using ENNReal.toReal_mono (by finiteness) he

end Volume

variable {H : Type*} [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H]
  [T2Space H] {m : Measure H} [IsFiniteMeasureOnCompacts m]

/-- A deliberately coarse bound suffices for exponential growth. -/
theorem integral_norm_le_volume_add_energy {f : H → ℂ} (hf : Continuous f)
    {S : Set H} (hS : IsCompact S) (hs : Function.support f ⊆ S) :
    (∫ x, ‖f x‖ ∂m) ≤ m.real S + ∫ x, ‖f x‖ ^ 2 ∂m := by
  have h₁ : IntegrableOn (fun _ : H => (1 : ℝ)) S m :=
    continuous_const.continuousOn.integrableOn_compact hS
  have h₂ : IntegrableOn (fun x => ‖f x‖ ^ 2) S m :=
    (hf.norm.pow 2).continuousOn.integrableOn_compact hS
  have hz (x : H) (hx : x ∉ S) : f x = 0 := by
    by_contra hn
    exact hx (hs hn)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S)
      (f := fun x => ‖f x‖) (fun x hx => by simp [hz x hx]),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S)
      (f := fun x => ‖f x‖ ^ 2) (fun x hx => by simp [hz x hx])]
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (h₁.add h₂)
    (ae_of_all _ fun x => ?_)).trans_eq ?_
  · change ‖f x‖ ≤ 1 + ‖f x‖ ^ 2
    nlinarith [sq_nonneg (‖f x‖ - 1)]
  · simp only [Pi.add_apply]
    rw [integral_add h₁ h₂, setIntegral_const, smul_eq_mul, mul_one]

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Group W] [Fintype W] (ρ : W →* V ≃ₗᵢ[ℝ] V) (v : V) (r : ℝ)

/-- Spectral majorization of the squared norms. A fixed smoothing factor
and the spectral weight of the original test can both enter `ν`. -/
def EnergyBound (m : Measure H) (f : ℕ → H → ℂ) : Prop :=
  ∃ ν : Measure (V →L[ℝ] ℂ), IsFiniteMeasure ν ∧
    (∀ᵐ z ∂ν, ‖Complex.reCLM.comp z‖ ≤ r) ∧ ∀ n,
    (∫ x, ‖f n x‖ ^ 2 ∂m) ≤ ∫ z, ‖∑ w, Complex.exp (z (ρ w v)) ^ n‖ ^ 2 ∂ν

variable {ρ v r} {f : ℕ → H → ℂ}

omit [TopologicalSpace H] [BorelSpace H] [T2Space H] [IsFiniteMeasureOnCompacts m] in
theorem EnergyBound.exponential (h : EnergyBound ρ v r m f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n, (∫ x, ‖f n x‖ ^ 2 ∂m) ≤ B * (Real.exp (r * ‖v‖) ^ 2) ^ n := by
  obtain ⟨ν, hν, hr, h⟩ := h
  refine ⟨ν.real Set.univ * (Fintype.card W : ℝ) ^ 2, by positivity, fun n => (h n).trans ?_⟩
  let R := Real.exp (r * ‖v‖)
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    (integrable_const (((Fintype.card W : ℝ) * R ^ n) ^ 2)) ?_).trans_eq ?_
  · filter_upwards [hr] with z hz
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    calc
      _ ≤ ∑ w : W, ‖Complex.exp (z (ρ w v)) ^ n‖ := norm_sum_le _ _
      _ ≤ ∑ _w : W, R ^ n := by
        refine Finset.sum_le_sum fun w _ => ?_
        rw [norm_pow, Complex.norm_exp]
        apply pow_le_pow_left₀ (Real.exp_pos _).le _ n
        apply Real.exp_le_exp.mpr
        have hb := (Complex.reCLM.comp z).le_of_opNorm_le hz (ρ w v)
        rw [LinearIsometryEquiv.norm_map] at hb
        exact (le_abs_self _).trans hb
      _ = _ := by simp
  · rw [integral_const, smul_eq_mul, mul_pow, ← pow_mul, Nat.mul_comm n, pow_mul, mul_assoc]

/-- A common rate for all trailing compacts and all spectral weights on
one strip. The initial constant can depend on both. -/
theorem integral_norm_rate [Group H] [IsTopologicalGroup H] [Measure.IsMulLeftInvariant m]
    (ρ : W →* V ≃ₗᵢ[ℝ] V) (v : V) (r : ℝ) {K : Set H}
    (hK : IsCompact K) (hi : (interior K).Nonempty) :
    ∃ R : ℝ, 0 < R ∧ ∀ f : ℕ → H → ℂ, (∀ n, Continuous (f n)) →
      (∃ L : Set H, IsCompact L ∧ ∀ n, Function.support (f n) ⊆ K ^ (n+1) * L) →
      EnergyBound ρ v r m f → ∃ C : ℝ, ∀ n, (∫ x, ‖f n x‖ ∂m) ≤ C * R ^ n := by
  obtain ⟨A, hA, ha⟩ := volume_rate m hK hi
  let D := Real.exp (r * ‖v‖) ^ 2
  have hD : 0 < D := by unfold D; positivity
  refine ⟨max A D, hD.trans_le (le_max_right _ _), ?_⟩
  rintro f hf ⟨L, hL, hs⟩ he
  obtain ⟨B, hB, hb⟩ := he.exponential
  refine ⟨m.real (K * L) + B, fun n => ?_⟩
  have hc : IsCompact (K ^ (n+1)) := by
    induction n with
    | zero => simpa using hK
    | succ n ih => rw [pow_succ]; exact ih.mul hK
  refine (integral_norm_le_volume_add_energy (hf n) (hc.mul hL) (hs n)).trans ?_
  rw [add_mul]
  exact add_le_add ((ha L hL n).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hA (le_max_left _ _) _) measureReal_nonneg))
    ((hb n).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hD.le (le_max_right _ _) _) hB))

end Langlands.Stabilization.Ordinary.Spectral.DiscretePowers
