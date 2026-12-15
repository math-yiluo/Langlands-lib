import Langlands.Global.GeneralLinearResidualDatumLaplaceWeight

/-! # Decay of the weighted contour numerator -/
noncomputable section
open Complex Langlands.Analysis MeasureTheory Set Submodule NumberField
open Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Langlands.Global.GeneralLinearResidual

/-- A uniform polynomial bound on the strip in the full imaginary variable. -/
def HasIntervalCentreStripGrowth {k : ℕ} {m d : Fin k → ℕ}
    {u : IntervalCentreEuclideanSpace m d} (hu : ‖u‖ = 1)
    (b a : ℝ) (g : (ℝ ∙ u)ᗮ → ℂ → ℂ) : Prop :=
  ∃ (B : ℝ) (N : ℕ), 0 ≤ B ∧ ∀ w ζ, ζ.re ∈ Icc b a →
    ‖g w ζ‖ ≤ B * (1 + ‖unitLineCoordinates u hu (w, ζ.im)‖) ^ N

private theorem mul_decay_of_growth {t B M x y : ℝ} {N p : ℕ}
    (ht : 0 < t) (hx : 0 ≤ x) (hB : 0 ≤ B) (h : t ^ (p + N) * x ≤ M)
    (hy : y ≤ B * t ^ N) : x * y ≤ M * B * t ^ (-(p : ℝ)) := by
  rw [Real.rpow_neg ht.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc
    _ ≤ x * (B * t ^ N) * t ^ p := by gcongr
    _ = t ^ (p + N) * x * B := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h hB

namespace DatumGramContour
variable {F : Type} [Field F] [NumberField F] {a b : ℕ} {d : Fin b → ℕ}
    {hd : ∑ i, (d i + 1) = a + 1} (C : DatumGramContour F a d hd)
    {f : (Fin b → ℝ) → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f)
    (i : Fin C.l) (D : HeightIntervalChart b) (hD : D.MatchesRanks d)
local notation "E" => IntervalCentreEuclideanSpace D.m D.d

include hf hs hD

theorem laplaceWeight_strip (x : D.Centre) {u : E} (hu : ‖u‖ = 1) (l r : ℝ) (p : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (w : (ℝ ∙ u)ᗮ) (ζ : ℂ), ζ.re ∈ Icc l r →
      (1 + ‖unitLineCoordinates u hu (w, ζ.im)‖) ^ p *
        ‖C.laplaceWeight f i (D.lineParameter x u w ζ)‖ ≤ M := by
  obtain ⟨h₁, hs₁⟩ := cuspidalDatumMellinProfile_contDiff_hasCompactSupport C.hi hf hs
  obtain ⟨h₂, hs₂⟩ := C.conj_profile_smooth hf hs
  obtain ⟨B, hB, h⟩ := D.laplace_strip_decay C.sourceMatrix (C.injective_planeFrequency D hD)
    h₁ hs₁ x hu l r p
  obtain ⟨A, hA, h'⟩ := D.laplace_frequency_decay (C.targetMatrix i) h₂ hs₂ x hu l r 0
  refine ⟨B * A, mul_nonneg hB hA, fun w ζ hζ => ?_⟩
  have ht := h' w ζ hζ
  rw [pow_zero, one_mul] at ht
  rw [laplaceWeight, norm_mul, ← mul_assoc]
  exact mul_le_mul (h w ζ hζ) ht (norm_nonneg _) hB

theorem stripDecay_laplaceWeight_mul (x : D.Centre) {u : E} (hu : ‖u‖ = 1) {l r : ℝ}
    {g : (ℝ ∙ u)ᗮ → ℂ → ℂ} (hg : HasIntervalCentreStripGrowth hu l r g) :
    HasIntervalCentreStripDecay hu l r
      (fun w ζ => C.laplaceWeight f i (D.lineParameter x u w ζ) * g w ζ) := by
  obtain ⟨B, N, hB, h⟩ := hg
  let p := Module.finrank ℝ (IntervalCentreEuclideanSpace D.m D.d) + 1
  obtain ⟨M, hM, h'⟩ := C.laplaceWeight_strip hf hs i D hD x hu l r (p + N)
  refine ⟨M * B, p, mul_nonneg hM hB, by exact_mod_cast Nat.lt_succ_self _, fun w ζ hζ => ?_⟩
  rw [norm_mul]
  exact mul_decay_of_growth (by positivity) (norm_nonneg _) hB (h' w ζ hζ) (h w ζ hζ)

/-- Insert the Laplace factors into a cleared numerator while preserving
slice holomorphy and joint measurability and gaining integrable strip decay. -/
theorem laplaceWeight_mul_strip (x : D.Centre) {u : E} (hu : ‖u‖ = 1) {l r : ℝ}
    {g : (ℝ ∙ u)ᗮ → ℂ → ℂ} (hg : ∀ᵐ w, DifferentiableOn ℂ (g w) (Icc l r ×ℂ univ))
    (hm : Measurable (Function.uncurry g)) (hp : HasIntervalCentreStripGrowth hu l r g) :
    let G := fun w : (ℝ ∙ u)ᗮ => fun ζ => C.laplaceWeight f i (D.lineParameter x u w ζ) * g w ζ
    (∀ᵐ w, DifferentiableOn ℂ (G w) (Icc l r ×ℂ univ)) ∧ Measurable (Function.uncurry G) ∧
      HasIntervalCentreStripDecay hu l r G := by
  intro G
  have hw := C.differentiable_laplaceWeight hf hs i
  refine ⟨?_, (hw.continuous.comp (D.continuous_lineParameter x u)).measurable.mul hm,
    C.stripDecay_laplaceWeight_mul hf hs i D hD x hu hp⟩
  filter_upwards [hg] with w h
  exact (hw.comp (D.differentiable_lineParameter x u w)).differentiableOn.mul h

end DatumGramContour
end Langlands.Global.GeneralLinearResidual
