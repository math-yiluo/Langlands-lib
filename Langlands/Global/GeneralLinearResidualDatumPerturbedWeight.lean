import Langlands.Global.GeneralLinearResidualDatumStripDecay

/-! # Compact perturbations of Laplace weights on interval strips -/
noncomputable section
open Complex Langlands.Analysis MeasureTheory Set Submodule NumberField
open Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Langlands.Global.GeneralLinearResidual

section
variable {r n : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin n)

/-- The change of Fourier frequency induced by an additive complex perturbation. -/
def blockFrequencyShift (T : Fin r → Fin n → ℝ) (s : Fin r → ℂ) : V :=
  WithLp.toLp 2 fun j => (blockHeightParameter T s j).im / (2 * Real.pi)

theorem continuous_blockFrequencyShift (T : Fin r → Fin n → ℝ) : Continuous (blockFrequencyShift T) := by
  unfold blockFrequencyShift
  refine (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp
    (f := fun s => fun j => (blockHeightParameter T s j).im / (2 * Real.pi)) ?_
  exact continuous_pi fun j => (Complex.continuous_im.comp ((continuous_apply j).comp
    (differentiable_blockHeightParameter T).continuous)).div_const _

namespace HeightIntervalChart
variable (C : HeightIntervalChart r) (T : Fin r → Fin n → ℝ)
local notation "E" => IntervalCentreEuclideanSpace C.m C.d

theorem laplace_perturbed_frequency_decay {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f)
    (x : C.Centre) {u : E} (hu : ‖u‖ = 1) (b a : ℝ) (p : ℕ)
    {K : Set (Fin r → ℂ)} (hK : IsCompact K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (w : (ℝ ∙ u)ᗮ) (ζ : ℂ), ζ.re ∈ Icc b a → ∀ s ∈ K,
      (1 + ‖C.planeFrequency T (unitLineCoordinates u hu (w, ζ.im))‖) ^ p *
        ‖compactHeightLaplace f (blockHeightParameter T (C.lineParameter x u w ζ + s))‖ ≤ M := by
  let σ : ℝ × (Fin r → ℂ) → V := fun v => WithLp.toLp 2 fun j =>
    (blockHeightParameter T (C.lineParameter x u 0 v.1 + v.2) j).re
  have hcont : Continuous σ := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp
      (f := fun v : ℝ × (Fin r → ℂ) => fun j =>
        (blockHeightParameter T (C.lineParameter x u 0 v.1 + v.2) j).re) ?_
    exact continuous_pi fun j => Complex.continuous_re.comp ((continuous_apply j).comp
      ((differentiable_blockHeightParameter T).continuous.comp
        ((((C.differentiable_lineParameter x u 0).continuous.comp
          Complex.continuous_ofReal).comp continuous_fst).add continuous_snd)))
  obtain ⟨M, hM, h⟩ := compactHeightLaplace_uniform_decay hf hs
    (((isCompact_Icc (a := b) (b := a)).prod hK).image hcont) p
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (continuous_blockFrequencyShift T).continuousOn
  refine ⟨(1 + |B|) ^ p * M, by positivity, fun w ζ hζ s hsK => ?_⟩
  let t := C.planeFrequency T (unitLineCoordinates u hu (w, ζ.im))
  let v := blockFrequencyShift T s
  have he : blockHeightParameter T (C.lineParameter x u w ζ + s) =
      shiftedHeightParameter (σ (ζ.re, s)) (t + v) := by
    have hπ : 2 * Real.pi ≠ 0 := by positivity
    funext j
    have ha (y : Fin r → ℂ) : blockHeightParameter T (y + s) j =
        blockHeightParameter T y j + blockHeightParameter T s j := by
      simp [blockHeightParameter, add_mul, Finset.sum_add_distrib]
    simp only [ha, C.blockHeightParameter_line T x hu w ζ]
    apply Complex.ext
    · simp [σ, ha, shiftedHeightParameter, stripRealPart]
    · simp [t, v, blockFrequencyShift, shiftedHeightParameter, mul_add, mul_div_cancel₀ _ hπ]
  have hv : ‖v‖ ≤ |B| := (hB s hsK).trans (le_abs_self B)
  have ht : 1 + ‖t‖ ≤ (1 + |B|) * (1 + ‖t + v‖) := by
    have hh := norm_sub_le (t + v) v
    rw [add_sub_cancel_right] at hh
    nlinarith [mul_nonneg (abs_nonneg B) (norm_nonneg (t + v))]
  rw [he]
  apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ht p) (norm_nonneg _))
  rw [mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h _ ⟨(ζ.re, s), ⟨hζ, hsK⟩, rfl⟩ (t + v)) (by positivity)

theorem laplace_perturbed_strip_decay (hT : Function.Injective (C.planeFrequency T))
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f)
    (x : C.Centre) {u : E} (hu : ‖u‖ = 1) (b a : ℝ) (p : ℕ)
    {K : Set (Fin r → ℂ)} (hK : IsCompact K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (w : (ℝ ∙ u)ᗮ) (ζ : ℂ), ζ.re ∈ Icc b a → ∀ s ∈ K,
      (1 + ‖unitLineCoordinates u hu (w, ζ.im)‖) ^ p *
        ‖compactHeightLaplace f (blockHeightParameter T (C.lineParameter x u w ζ + s))‖ ≤ M := by
  obtain ⟨L, hL⟩ := (C.planeFrequency T).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hT)
  let A := L.toContinuousLinearMap
  have hbound (v : E) : 1 + ‖v‖ ≤ (1 + ‖A‖) * (1 + ‖C.planeFrequency T v‖) := by
    have he : A (C.planeFrequency T v) = v := DFunLike.congr_fun hL v
    have hh := A.le_opNorm (C.planeFrequency T v)
    rw [he] at hh
    nlinarith [norm_nonneg A, norm_nonneg (C.planeFrequency T v)]
  obtain ⟨M, hM, h⟩ := C.laplace_perturbed_frequency_decay T hf hs x hu b a p hK
  refine ⟨(1 + ‖A‖) ^ p * M, by positivity, fun w ζ hζ s hsK => ?_⟩
  apply le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (hbound (unitLineCoordinates u hu (w, ζ.im))) p) (norm_nonneg _))
  rw [mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h w ζ hζ s hsK) (by positivity)

end HeightIntervalChart
end
namespace DatumGramContour
variable {F : Type} [Field F] [NumberField F] {a b : ℕ} {d : Fin b → ℕ}
    {hd : ∑ i, (d i + 1) = a + 1} (C : DatumGramContour F a d hd)
    {f : (Fin b → ℝ) → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f)
    (i : Fin C.l) (D : HeightIntervalChart b) (hD : D.MatchesRanks d)
local notation "E" => IntervalCentreEuclideanSpace D.m D.d

include hf hs hD

theorem laplaceWeight_perturbed_strip (x : D.Centre) {u : E} (hu : ‖u‖ = 1) (l r : ℝ) (p : ℕ)
    {K : Set (Fin b → ℂ)} (hK : IsCompact K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (w : (ℝ ∙ u)ᗮ) (ζ : ℂ), ζ.re ∈ Icc l r → ∀ s ∈ K,
      (1 + ‖unitLineCoordinates u hu (w, ζ.im)‖) ^ p *
        ‖C.laplaceWeight f i (D.lineParameter x u w ζ + s)‖ ≤ M := by
  obtain ⟨h₁, hs₁⟩ := cuspidalDatumMellinProfile_contDiff_hasCompactSupport C.hi hf hs
  obtain ⟨h₂, hs₂⟩ := C.conj_profile_smooth hf hs
  obtain ⟨B, hB, h⟩ := D.laplace_perturbed_strip_decay C.sourceMatrix (C.injective_planeFrequency D hD)
    h₁ hs₁ x hu l r p hK
  obtain ⟨A, hA, h'⟩ := D.laplace_perturbed_frequency_decay (C.targetMatrix i) h₂ hs₂ x hu l r 0 hK
  refine ⟨B * A, mul_nonneg hB hA, fun w ζ hζ s hsK => ?_⟩
  have ht := h' w ζ hζ s hsK
  rw [pow_zero, one_mul] at ht
  rw [laplaceWeight, norm_mul, ← mul_assoc]
  exact mul_le_mul (h w ζ hζ s hsK) ht (norm_nonneg _) hB

end DatumGramContour
end Langlands.Global.GeneralLinearResidual
