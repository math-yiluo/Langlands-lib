import Langlands.Shimura.Unitary.HarrisBallRadialOrthant
import Langlands.Shimura.Unitary.HarrisEllipticOrbitalBall
import Langlands.Shimura.Unitary.HarrisSplitOrbitalBall
import Langlands.Shimura.Unitary.HarrisSplitWeightedOrbitalKernel
import Batteries.Tactic.OpenPrivate

/-! # Weighted split orbital integrals on a height window of the Harris ball -/

noncomputable section

open Langlands.Analysis
open MeasureTheory Set
open scoped BigOperators ENNReal

set_option autoImplicit false

namespace Langlands.Shimura

open private squaredModuli measurable_squaredModuli map_squaredModuli_volume
  from Langlands.Shimura.Unitary.HarrisBallRadialOrthant

variable {n : ℕ}

local notation "V" => (Fin (n + 1) → ℂ)
local notation "W" => (Fin n → ℂ)
local notation "P" => (Fin n → ℝ)
local notation "coords" => fun b => harrisSiegelLogarithmicCoordinates (harrisBallToSiegel b)

/-- A window of length one in the logarithmic split direction. -/
def harrisSplitBallHeightWindow (n : ℕ) : Set (Fin (n + 1) → ℂ) :=
  {b | (harrisSiegelLogarithmicCoordinates (harrisBallToSiegel b)).1 ∈ Ioo (0 : ℝ) 1}

private theorem measurable_coords : Measurable (coords : V → ℝ × (ℝ × W)) :=
  measurable_harrisSiegelLogarithmicCoordinates.comp (measurable_harrisBallCoordinates _)

theorem measurableSet_harrisSplitBallHeightWindow : MeasurableSet (harrisSplitBallHeightWindow n) :=
  measurable_coords.fst measurableSet_Ioo

private theorem lintegral_siegelLogCoordinates (f : ℝ × (ℝ × W) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ b, f (coords b) ∂ballMeasure (n + 1)) =
      ENNReal.ofReal (4 / Complex.normSq (harrisSiegelMatrix n).det) * ∫⁻ p, f p := by
  let a := Complex.normSq (harrisSiegelMatrix n).det
  have ha : 0 < a := Complex.normSq_pos.mpr (harrisSiegelMatrix_det_ne_zero n)
  have h := (harrisBallSiegelMeasure n (f ∘ harrisSiegelLogarithmicCoordinates)
    (hf.comp measurable_harrisSiegelLogarithmicCoordinates)).symm.trans
    (harrisSiegelLogarithmicMeasure n f hf)
  change ENNReal.ofReal a * (∫⁻ b, f (coords b) ∂ballMeasure (n + 1)) =
    4 * (∫⁻ p, f p) at h
  rw [ENNReal.ofReal_div_of_pos ha, ENNReal.div_eq_inv_mul, mul_assoc]
  norm_num only [ENNReal.ofReal_ofNat]
  rw [← h, ← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr ha).ne'
    ENNReal.ofReal_ne_top, one_mul]

private theorem lintegral_splitBallHeightWindow (f : ℝ × P → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ b in harrisSplitBallHeightWindow n,
      f ((coords b).2.1, squaredModuli (coords b).2.2) ∂ballMeasure (n + 1)) =
      (ENNReal.ofReal (4 / Complex.normSq (harrisSiegelMatrix n).det) *
        ENNReal.ofReal Real.pi ^ n) *
        ∫⁻ x, (∫⁻ v : ℝ, f (v, x)) ∂positiveOrthantMeasure n := by
  let H : Set ℝ := Ioo 0 1
  let F (p : ℝ × (ℝ × W)) := (Prod.fst ⁻¹' H).indicator
    (fun p : ℝ × (ℝ × W) => f (p.2.1, squaredModuli p.2.2)) p
  have hH : MeasurableSet H := measurableSet_Ioo
  have hf' : Measurable (fun p : ℝ × W => f (p.1, squaredModuli p.2)) :=
    hf.comp (measurable_fst.prodMk (measurable_squaredModuli.comp measurable_snd))
  have hF : Measurable F := (hf'.comp measurable_snd).indicator (measurable_fst hH)
  rw [← lintegral_indicator measurableSet_harrisSplitBallHeightWindow]
  change (∫⁻ b, F (coords b) ∂ballMeasure (n + 1)) = _
  rw [lintegral_siegelLogCoordinates F hF]
  have hprod :
      (∫⁻ p, F p) = ∫⁻ p : ℝ × W, f (p.1, squaredModuli p.2) := by
    rw [Measure.volume_eq_prod, lintegral_prod_symm' F hF]
    apply lintegral_congr
    intro p
    change (∫⁻ x : ℝ, H.indicator (fun _ => f (p.1, squaredModuli p.2)) x) = _
    rw [lintegral_indicator hH, lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
    norm_num
  rw [hprod, Measure.volume_eq_prod, lintegral_prod_symm' _ hf']
  let g (p : P) := ∫⁻ v : ℝ, f (v, p)
  change _ * (∫⁻ x : W, g (squaredModuli x)) = _ * (∫⁻ x, g x ∂positiveOrthantMeasure n)
  have hg : Measurable g := hf.lintegral_prod_left'
  rw [← lintegral_map hg measurable_squaredModuli,
    map_squaredModuli_volume, lintegral_smul_measure, smul_eq_mul, mul_assoc]

/-- On a unit logarithmic height window the split orbital height bound
has the decay `cosh(t)^(-η)`, with the split eigenvalue gaps included. -/
def HarrisSplitBallOrbitalBoundStatement : Prop :=
  ∀ (n : ℕ) (η : ℝ), 0 < η →
    ∃ K : ℝ, 0 < K ∧ ∀ (u : Fin n → ℂ) (t : ℝ), (∀ i, ‖u i‖ = 1) → 0 < t →
      ENNReal.ofReal (2 * Real.sinh t * ∏ i, (2 * (Real.cosh t - (u i).re))) *
        (∫⁻ b in harrisSplitBallHeightWindow n, ENNReal.ofReal
          (harrisRankOneSquaredHeight (harrisSplitBallConjugate u t b) ^
            (-(((n : ℝ) + 1 + η) / 2))) ∂ballMeasure (n + 1)) ≤
      ENNReal.ofReal (K * Real.cosh t ^ (-η))

theorem harrisSplitBallOrbitalBound : HarrisSplitBallOrbitalBoundStatement := by
  intro n η hη
  obtain ⟨K, hK, hbnd⟩ := harrisSplitWeightedOrbitalKernel_bound n η hη
  let a := Complex.normSq (harrisSiegelMatrix n).det
  let c := (4 / a) * Real.pi ^ n
  have ha : 0 < a := Complex.normSq_pos.mpr (harrisSiegelMatrix_det_ne_zero n)
  have hc : 0 < c := mul_pos (div_pos (by norm_num) ha) (pow_pos Real.pi_pos _)
  refine ⟨c * K, mul_pos hc hK, fun u t hu ht => ?_⟩
  let s := (n : ℝ) + 1 + η
  have hs : 0 < s := by dsimp [s]; positivity
  let v (p : ℝ × (Fin n → ℝ)) : ℂ :=
    ((Real.cosh t + ∑ i, (Real.cosh t - (u i).re) * p.2 i : ℝ) : ℂ) +
      ((-(∑ i, (u i).im * p.2 i) + 2 * Real.sinh t * p.1 : ℝ) : ℂ) * Complex.I
  let f (p : ℝ × (Fin n → ℝ)) := ENNReal.ofReal (‖v p‖ ^ (-s))
  have hp : ContinuousOn (fun x : ℝ => x ^ (-s)) ({0} : Set ℝ)ᶜ := by
    intro x hx
    exact (Real.continuousAt_rpow_const x (-s) (Or.inl hx)).continuousWithinAt
  have hv : Continuous v := by
    unfold v
    fun_prop
  have hf : Measurable f :=
    ((hp.measurable_of_countable_compl (by simp)).comp hv.norm.measurable).ennreal_ofReal
  have hball : ∀ᵐ b ∂(ballMeasure (n + 1)).restrict (harrisSplitBallHeightWindow n),
      b ∈ harrisNegativeBallSet (n + 1) := by
    apply ae_restrict_of_ae
    rw [ae_iff]
    exact ballMeasure_compl
  have hle :
      (∫⁻ b in harrisSplitBallHeightWindow n, ENNReal.ofReal (harrisRankOneSquaredHeight
        (harrisSplitBallConjugate u t b) ^ (-(s / 2))) ∂ballMeasure (n + 1)) ≤
      ∫⁻ b in harrisSplitBallHeightWindow n,
        f ((coords b).2.1, squaredModuli (coords b).2.2) ∂ballMeasure (n + 1) := by
    apply lintegral_mono_ae
    filter_upwards [hball] with b hb
    let M := harrisSplitBallConjugate u t b
    let last := Fin.last (n + 1)
    let p : ℝ × (Fin n → ℝ) := ((coords b).2.1, squaredModuli (coords b).2.2)
    have hRe : 0 < (v p).re := by
      simp only [v, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
      apply add_pos_of_pos_of_nonneg (Real.cosh_pos _)
      exact Finset.sum_nonneg fun i _ => mul_nonneg
        (sub_nonneg.mpr ((Complex.re_le_norm _).trans ((hu i).trans_le (Real.one_le_cosh _))))
        (Complex.normSq_nonneg _)
    have hlast : M last last = v p := by
      change harrisSplitBallConjugate u t b last last = v p
      rw [harrisSplitOrbitalBall n u t b hb]
      apply Complex.ext
      · simp [p, v, squaredModuli, Complex.mul_re, sub_mul, Complex.re_sum, Complex.add_re]
      · simp [p, v, squaredModuli, Complex.mul_im, Complex.im_sum]
    have hpos : 0 < Complex.normSq (M last last) :=
      Complex.normSq_pos.mpr fun h => (ne_of_gt hRe) (by simp [← hlast, h])
    have hM : Complex.normSq (M last last) ≤ harrisRankOneSquaredHeight M := by
      exact (Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (M last j))
        (Finset.mem_univ _)).trans (Finset.single_le_sum
          (fun i _ => Finset.sum_nonneg (fun j _ => Complex.normSq_nonneg (M i j)))
          (Finset.mem_univ _))
    have h := Real.rpow_le_rpow_of_nonpos hpos hM (by linarith : -(s / 2) ≤ 0)
    rw [Complex.normSq_eq_norm_sq, ← Real.rpow_natCast,
      ← Real.rpow_mul (norm_nonneg _), show (↑(2 : ℕ) : ℝ) * -(s / 2) = -s by push_cast; ring,
      hlast] at h
    exact ENNReal.ofReal_le_ofReal h
  rw [lintegral_splitBallHeightWindow f hf] at hle
  refine (mul_le_mul_right hle _).trans ?_
  rw [← ENNReal.ofReal_pow Real.pi_pos.le, ← ENNReal.ofReal_mul (div_nonneg (by norm_num) ha.le)]
  change _ * (ENNReal.ofReal c * _) ≤ _
  rw [mul_left_comm, mul_assoc c K, ENNReal.ofReal_mul hc.le]
  exact mul_le_mul_right ((hbnd u hu).1 t ht) _

end Langlands.Shimura
