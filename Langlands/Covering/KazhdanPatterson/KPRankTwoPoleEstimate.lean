import Langlands.Covering.KazhdanPatterson.KPRankTwoPoleRemainder
import Langlands.Covering.KazhdanPatterson.KPRankTwoScatteringWord

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

namespace Langlands.KazhdanPatterson.RankTwoMoments

open _root_.MeasureTheory Filter Set
open scoped _root_.Topology Real

variable {I : Type} {d e : I → ℝ → ℂ}

/-- Summable L¹ and point bounds, with a summable family of bounds on the
first differences from zero in a fixed unit interval. -/
def IsPoleNumerator (d : I → ℝ → ℂ) : Prop :=
  (∀ i, Integrable (d i)) ∧ (Summable fun i => ∫ s, ‖d i s‖) ∧
  (Summable fun i => d i 0) ∧ ∃ B : I → ℝ, Summable B ∧
    ∀ i s, |s| ≤ 1 → ‖d i s - d i 0‖ ≤ B i * |s|

private theorem gaussian_diff (s : ℝ) (hs : |s| ≤ 1) :
    ‖1 - Complex.exp (-π * (s : ℂ) ^ 2)‖ ≤ π * |s| := by
  rw [← Complex.ofReal_neg, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by simp [Real.pi_pos.le]) (sq_nonneg _))))]
  have h := Real.add_one_le_exp (-π * s ^ 2)
  have h' := mul_le_mul_of_nonneg_left (show s ^ 2 ≤ |s| by
    rw [← sq_abs, sq]; exact mul_le_of_le_one_right (abs_nonneg _) hs) Real.pi_pos.le
  linarith

private theorem poleRemainder_bound {f : ℝ → ℂ} {B : ℝ}
    (hb : ∀ s, |s| ≤ 1 → ‖f s - f 0‖ ≤ B * |s|) (s : ℝ) (hs : s ≠ 0) :
    ‖poleRemainder f s‖ ≤ (B + ‖f 0‖ * π) * (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) s +
      (‖f s‖ + ‖f 0‖ * Real.exp (-π * s ^ 2)) := by
  have ha := abs_pos.mpr hs
  have hp : 1 ≤ 2 * π := by linarith [Real.pi_gt_three]
  rw [poleRemainder, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, Complex.norm_ofNat]
  refine (div_le_div_of_nonneg_left (norm_nonneg _) ha (le_mul_of_one_le_left ha.le hp)).trans ?_
  by_cases h : |s| ≤ 1
  · rw [indicator_of_mem (show s ∈ Icc (-1 : ℝ) 1 from abs_le.mp h), mul_one]
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [div_le_iff₀ ha, add_mul, mul_assoc ‖f 0‖,
      show f s - f 0 * Complex.exp (-π * (s : ℂ) ^ 2) =
        (f s - f 0) + f 0 * (1 - Complex.exp (-π * (s : ℂ) ^ 2)) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul]
    exact add_le_add (hb s h) (mul_le_mul_of_nonneg_left (gaussian_diff s h) (norm_nonneg _))
  · rw [indicator_of_notMem (show s ∉ Icc (-1 : ℝ) 1 from mt abs_le.mpr h), mul_zero, zero_add]
    refine (div_le_self (norm_nonneg _) (le_of_not_ge h)).trans ((norm_sub_le _ _).trans ?_)
    rw [norm_mul, ← Complex.ofReal_neg, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      ← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

theorem IsPoleNumerator.remainder (h : IsPoleNumerator d) :
    (∀ i, Integrable (poleRemainder (d i))) ∧ Summable (fun i => ∫ s, ‖poleRemainder (d i) s‖) := by
  obtain ⟨hd, hs, h0, B, hB, hb⟩ := h
  let χ := (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ))
  let g (s : ℝ) := Real.exp (-π * s ^ 2)
  have hχ : Integrable χ :=
    (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
  have hg : Integrable g := integrable_exp_neg_mul_sq Real.pi_pos
  let b (i : I) := B i + ‖d i 0‖ * π
  have hm (i : I) : AEStronglyMeasurable (poleRemainder (d i)) volume := by
    unfold poleRemainder
    have hi := (hd i).aemeasurable
    apply AEMeasurable.aestronglyMeasurable
    exact (hi.sub (by fun_prop)).div (by fun_prop)
  have hi (i : I) := (hχ.const_mul (b i)).add ((hd i).norm.add (hg.const_mul ‖d i 0‖))
  have ha (i : I) := (volume.ae_ne (0 : ℝ)).mono fun s => poleRemainder_bound (hb i) s
  have hr (i : I) : Integrable (poleRemainder (d i)) := (hi i).mono' (hm i) (ha i)
  refine ⟨hr, Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) ?_
    (((hB.add (h0.norm.mul_right π)).mul_right (∫ s, χ s)).add
      (hs.add (h0.norm.mul_right (∫ s, g s))))⟩
  intro i
  refine (integral_mono_ae (hr i).norm (hi i) (ha i)).trans ?_
  rw [integral_add' (hχ.const_mul (b i)) ((hd i).norm.add (hg.const_mul ‖d i 0‖)),
    integral_add' (hd i).norm (hg.const_mul ‖d i 0‖), integral_const_mul, integral_const_mul]

theorem IsPoleNumerator.tendsto {W : Type} {v : I → ℝ → W → Pair}
    (hd : IsPoleNumerator d) (he : IsPoleNumerator e) (h : ∀ i, d i 0 = e i 0)
    (hv : ∀ i w, UnitaryLine fun s => v i s w) (l : List (W × ℕ × ℤ)) :
    Tendsto (fun R => ∑' i, ∫ s, word l (v i s) * pairedPole (d i) (e i) R s)
      atTop (𝓝 (∑' i, word l (v i 0) * d i 0)) :=
  tendsto_tsum_pairedPole hv h hd.2.2.1 hd.remainder.1 he.remainder.1
    hd.remainder.2 he.remainder.2 l

open Langlands.Unramified Langlands.Correspondence Langlands.Global CompletionPadic

variable {K : Type} [Field K] [NumberField K] (V : Finset (FinitePlace K))
local notation "W" => {v // v ∉ V}
local notation "Words" => List (W × ℕ × ℤ)

/-- The nondecaying trace for two scattering weights on ordinary sections.
Only the empty-word traces need a difference estimate. -/
theorem tendsto_scattering_pairedPole {n : I → ℕ}
    (M N : ∀ i, ℝ → Matrix (Fin (n i)) (Fin (n i)) ℂ)
    (L : ∀ i, ℝ → Fin (n i) → (AdelicGL K 2 → ℂ) →ₗ[ℂ] ℂ)
    (B : ∀ i, ℝ → Fin (n i) → AdelicGL K 2 → ℂ)
    {z : I → W → Pair} (hz : ∀ i w j, ‖(z i w j : ℂ)‖ = 1)
    (hB : ∀ i s k (w : W), IsOrdinarySectionAt w.val (inducingTwist w.val (z i w) s) (B i s k))
    (hd : IsPoleNumerator fun i s => scatteringWord V (M i s) (L i s) (B i s) [])
    (he : IsPoleNumerator fun i s => scatteringWord V (N i s) (L i s) (B i s) [])
    (h : ∀ i, scatteringWord V (M i 0) (L i 0) (B i 0) [] =
      scatteringWord V (N i 0) (L i 0) (B i 0) []) (l : Words) :
    Tendsto (fun R => ∑' i, ∫ s, pairedPole
      (fun t => scatteringWord V (M i t) (L i t) (B i t) l)
      (fun t => scatteringWord V (N i t) (L i t) (B i t) l) R s)
      atTop (𝓝 (∑' i, scatteringWord V (M i 0) (L i 0) (B i 0) l)) := by
  let v (i : I) (s : ℝ) (w : W) := inducingTwist w.val (z i w) s
  have hv (i : I) (w : W) : UnitaryLine fun s => v i s w :=
    unitaryLine_inducingTwist w.val (hz i w)
  have heq (i : I) (s : ℝ) (A : Matrix (Fin (n i)) (Fin (n i)) ℂ) :
      scatteringWord V A (L i s) (B i s) l =
        word l (v i s) * scatteringWord V A (L i s) (B i s) [] :=
    scatteringWord_eq V _ _ _ (z := v i s) (hB i s) l
  simp_rw [heq]
  refine (hd.tendsto he h hv l).congr fun R => tsum_congr fun i => ?_
  apply integral_congr_ae
  refine ae_of_all _ fun s => ?_
  simp only [pairedPole]
  ring

end Langlands.KazhdanPatterson.RankTwoMoments
