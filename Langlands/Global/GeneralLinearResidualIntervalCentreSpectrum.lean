import Langlands.Global.GeneralLinearResidualIntervalParameters
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Null fibres of the unramified spectrum on a positive-dimensional interval slice -/

noncomputable section

open MeasureTheory MeasureTheory.Measure Set

set_option autoImplicit false

namespace Langlands.Global.GeneralLinearResidual

private theorem addHaar_linearMap_preimage_singleton_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsAddHaarMeasure μ]
    {ℓ : E →ₗ[ℝ] ℝ} (hℓ : ℓ ≠ 0) (a : ℝ) : μ (ℓ ⁻¹' {a}) = 0 := by
  by_cases h : (ℓ ⁻¹' ({a} : Set ℝ)).Nonempty
  · obtain ⟨x, hx⟩ := h
    have hxa : ℓ x = a := hx
    let A : AffineSubspace ℝ E := AffineSubspace.mk' x (LinearMap.ker ℓ)
    have heq : ℓ ⁻¹' {a} = (A : Set E) := by
      ext y
      simp [A, AffineSubspace.mem_mk', vsub_eq_sub, map_sub, hxa, sub_eq_zero]
    rw [heq]
    refine addHaar_affineSubspace μ A fun he => hℓ (LinearMap.ker_eq_top.mp ?_)
    have hd := congrArg AffineSubspace.direction he
    simpa [A, AffineSubspace.direction_mk'] using hd
  · rw [Set.not_nonempty_iff_eq_empty.mp h, measure_empty]

private theorem addHaar_mul_exp_linearMap_preimage_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsAddHaarMeasure μ]
    {ℓ : E →ₗ[ℝ] ℝ} (hℓ : ℓ ≠ 0) {a : ℂ} (ha : a ≠ 0) {S : Set ℂ} (hS : S.Countable) :
    μ ((fun z => a * Complex.exp ((ℓ z : ℂ) * Complex.I)) ⁻¹' S) = 0 := by
  let e (x : ℝ) := a * Complex.exp ((x : ℂ) * Complex.I)
  have hmul : Function.Injective (fun w : ℂ => a * w) := fun _ _ he => mul_left_cancel₀ ha he
  have him : Function.Injective (fun x : ℝ => (x : ℂ) * Complex.I) :=
    fun _ _ he => Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero he)
  have hs : (e ⁻¹' S).Countable := ((hS.preimage hmul).preimage_cexp).preimage him
  exact (measure_preimage_eq_zero_iff_of_countable hs).mpr
    (fun x _ => addHaar_linearMap_preimage_singleton_eq_zero μ hℓ x)

variable {k : ℕ}

/-- The multiset of unramified parameters of the interval blocks with imaginary
centre shifts. The fixed parameters include the offsets within each interval. -/
def intervalUnramifiedSpectrum (m d : Fin k → ℕ)
    (a : ∀ i, Fin (m i * d i) → ℂˣ) (q : ℝ) (s : IntervalCentreSpace m d) : Multiset ℂ :=
  (Finset.univ : Finset (Σ i, Fin (m i * d i))).val.map fun j =>
    (a j.1 j.2 : ℂ) * Complex.exp (((-Real.log q * s.val j.1 : ℝ) : ℂ) * Complex.I)

/-- On an interval centre space of positive dimension, each fixed Satake
multiset occurs only on a Haar-null subset. -/
theorem ae_intervalUnramifiedSpectrum_ne (m d : Fin k → ℕ) (hk : 1 < k)
    (hm : ∀ i, 0 < m i) (hd : ∀ i, 0 < d i) (a : ∀ i, Fin (m i * d i) → ℂˣ)
    {q : ℝ} (hq : 1 < q) (μ : Measure (IntervalCentreSpace m d)) [IsAddHaarMeasure μ]
    (A : Multiset ℂ) : ∀ᵐ s ∂μ, intervalUnramifiedSpectrum m d a q s ≠ A := by
  classical
  have hdim : 0 < Module.finrank ℝ (IntervalCentreSpace m d) := by
    rw [finrank_intervalCentreSpace m d (by omega) hm hd]
    omega
  obtain ⟨s₀, hs₀⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hdim
  obtain ⟨i, hi⟩ : ∃ i : Fin k, s₀.val i ≠ 0 := by
    by_contra! h
    exact hs₀ (Subtype.ext (funext h))
  let j : Fin (m i * d i) := ⟨0, Nat.mul_pos (hm i) (hd i)⟩
  let ℓ : IntervalCentreSpace m d →ₗ[ℝ] ℝ :=
    (-Real.log q) • ((LinearMap.proj i).comp (intervalCentreForm m d).ker.subtype)
  have hℓ : ℓ ≠ 0 := by
    intro h
    have he : ℓ s₀ = 0 := by rw [h]; rfl
    change -Real.log q * s₀.val i = 0 at he
    exact (mul_ne_zero (neg_ne_zero.mpr (Real.log_pos hq).ne') hi) he
  have hnull := addHaar_mul_exp_linearMap_preimage_eq_zero μ hℓ (a i j).ne_zero
    A.toFinset.finite_toSet.countable
  filter_upwards [compl_mem_ae_iff.mpr hnull] with s hs
  intro he
  apply hs
  change (a i j : ℂ) * Complex.exp (((-Real.log q * s.val i : ℝ) : ℂ) * Complex.I) ∈ A.toFinset
  rw [Multiset.mem_toFinset]
  rw [← he]
  exact Multiset.mem_map.mpr ⟨⟨i, j⟩, by simp, rfl⟩

/-- A field of vectors supported at a single Satake multiset vanishes almost
everywhere on a positive-dimensional interval centre space. -/
theorem ae_eq_zero_of_intervalUnramifiedSpectrum_eq_on_support
    (m d : Fin k → ℕ) (hk : 1 < k) (hm : ∀ i, 0 < m i) (hd : ∀ i, 0 < d i)
    (a : ∀ i, Fin (m i * d i) → ℂˣ) {q : ℝ} (hq : 1 < q)
    (μ : Measure (IntervalCentreSpace m d)) [IsAddHaarMeasure μ] (A : Multiset ℂ)
    {V : IntervalCentreSpace m d → Type*} [∀ s, Zero (V s)] (v : ∀ s, V s)
    (hv : ∀ᵐ s ∂μ, v s ≠ 0 → intervalUnramifiedSpectrum m d a q s = A) :
    ∀ᵐ s ∂μ, v s = 0 := by
  filter_upwards [hv, ae_intervalUnramifiedSpectrum_ne m d hk hm hd a hq μ A] with s hs hne
  by_contra h
  exact hne (hs h)

end Langlands.Global.GeneralLinearResidual
