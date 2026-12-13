import Langlands.Global.GeneralLinearResidualBlockSwapContourKernel
import Langlands.Analysis.VerticalLineShiftSimplePoles
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-! # Rapid decay of the compact-height weight on the two-block contour -/

noncomputable section

open Complex Filter MeasureTheory Set
open scoped ComplexConjugate Topology

set_option autoImplicit false

namespace Langlands.Global.CuspidalPairEisenstein

open Langlands.Analysis

local notation "V[" n "]" => EuclideanSpace ℝ (Fin n)

private theorem shiftedHeightParameter_line {n : ℕ} (d : Fin n → ℝ) (z : ℂ) :
    shiftedHeightParameter (z.re • WithLp.toLp 2 d) ((z.im / (2 * Real.pi)) • WithLp.toLp 2 d) =
      fun j => z * (d j : ℂ) := by
  have hπ : 2 * Real.pi ≠ 0 := by positivity
  funext j
  change ((z.re * d j : ℝ) : ℂ) +
      ((2 * Real.pi * (z.im / (2 * Real.pi) * d j) : ℝ) : ℂ) * I = _
  have hmul : 2 * Real.pi * (z.im / (2 * Real.pi) * d j) = z.im * d j := by
    rw [← mul_assoc, mul_div_cancel₀ _ hπ]
  rw [hmul, Complex.ofReal_mul, Complex.ofReal_mul]
  calc
    _ = ((z.re : ℂ) + z.im * I) * (d j : ℂ) := by ring
    _ = _ := congrArg (· * (d j : ℂ)) (Complex.re_add_im z)

private theorem compactHeightLaplace_line_decay {n : ℕ} {f : V[n] → ℂ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hS : HasCompactSupport f)
    (d : Fin n → ℝ) (b a : ℝ) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, z.re ∈ Icc b a →
      (1 + ‖(z.im / (2 * Real.pi)) • (WithLp.toLp 2 d : V[n])‖) ^ p *
        ‖compactHeightLaplace f (fun j => z * (d j : ℂ))‖ ≤ C := by
  let D : V[n] := WithLp.toLp 2 d
  have hK : IsCompact ((fun x : ℝ => x • D) '' Icc b a) :=
    isCompact_Icc.image (continuous_id.smul continuous_const)
  obtain ⟨C, hC, h⟩ := compactHeightLaplace_uniform_decay hf hS hK p
  refine ⟨C, hC, fun z hz => ?_⟩
  have hh := h (z.re • D) ⟨z.re, hz, rfl⟩ ((z.im / (2 * Real.pi)) • D)
  rwa [shiftedHeightParameter_line d z] at hh

/-- Every power of the imaginary parameter times the absolute value of
the compact-height Gram weight is bounded throughout a fixed real strip.
The target direction is real, so its transformed real shifts stay compact. -/
theorem blockSwapContourWeight_uniform_decay {n : ℕ} {source : V[1] → ℂ} {target : V[n] → ℂ}
    (hs : ContDiff ℝ (⊤ : ℕ∞) source) (hss : HasCompactSupport source)
    (ht : ContDiff ℝ (⊤ : ℕ∞) target) (hts : HasCompactSupport target)
    (d : Fin n → ℝ) (b a : ℝ) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, z.re ∈ Icc b a →
      (1 + |z.im|) ^ p * ‖blockSwapContourWeight source target (fun j => (d j : ℂ)) z‖ ≤ C := by
  let e : Fin 1 → ℝ := fun _ => 1
  let target' : V[n] → ℂ := fun y => conj (target y)
  have ht' : ContDiff ℝ (⊤ : ℕ∞) target' := Complex.conjCLE.contDiff.comp ht
  have hts' : HasCompactSupport target' := by
    have he : Function.support target' = Function.support target := by
      ext y
      simp [target', Function.mem_support]
    change IsCompact (closure (Function.support target'))
    rw [he]
    exact hts
  obtain ⟨C, hC, hsource⟩ := compactHeightLaplace_line_decay hs hss e b a p
  obtain ⟨D, hD, htarget⟩ := compactHeightLaplace_line_decay ht' hts' (fun j => -d j) b a 0
  refine ⟨(1 + 2 * Real.pi) ^ p * C * D, by positivity, fun z hz => ?_⟩
  let x : V[1] := (z.im / (2 * Real.pi)) • WithLp.toLp 2 e
  have hπ : 0 < 2 * Real.pi := by positivity
  have hScale : |z.im| ≤ (2 * Real.pi) * ‖x‖ := by
    have heq : |z.im| = (2 * Real.pi) * ‖x 0‖ := by
      change |z.im| = (2 * Real.pi) * ‖z.im / (2 * Real.pi) * 1‖
      rw [mul_one, Real.norm_eq_abs, abs_div, abs_of_pos hπ, mul_div_cancel₀ _ hπ.ne']
    rw [heq]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x 0) hπ.le
  have hScale' : 1 + |z.im| ≤ (1 + 2 * Real.pi) * (1 + ‖x‖) := by
    nlinarith [norm_nonneg x, hπ.le]
  have hS : (1 + ‖x‖) ^ p * ‖compactHeightLaplace source (fun _ => z)‖ ≤ C := by
    simpa [e, x] using hsource z hz
  have hT : ‖compactHeightLaplace target' (fun j => -(z * (d j : ℂ)))‖ ≤ D := by
    simpa only [pow_zero, one_mul, Complex.ofReal_neg, mul_neg] using htarget z hz
  unfold blockSwapContourWeight
  rw [norm_mul]
  calc
    _ ≤ ((1 + 2 * Real.pi) * (1 + ‖x‖)) ^ p *
        (‖compactHeightLaplace source (fun _ => z)‖ *
          ‖compactHeightLaplace target' (fun j => -(z * (d j : ℂ)))‖) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hScale' _)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = (1 + 2 * Real.pi) ^ p *
        ((1 + ‖x‖) ^ p * ‖compactHeightLaplace source (fun _ => z)‖) *
          ‖compactHeightLaplace target' (fun j => -(z * (d j : ℂ)))‖ := by
      rw [mul_pow]
      ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hS (by positivity)) hT
      (norm_nonneg _) (by positivity)

/-- Polynomial growth in the absolute imaginary part throughout a closed
vertical strip. -/
def HasPolynomialGrowthOnVerticalStrip (b a : ℝ) (g : ℂ → ℂ) : Prop :=
  ∃ (C : ℝ) (p : ℕ), 0 ≤ C ∧ ∀ z : ℂ, z.re ∈ Icc b a →
    ‖g z‖ ≤ C * (1 + |z.im|) ^ p

set_option maxHeartbeats 800000 in
/-- Polynomial strip growth of the cleared pairing suffices for the
whole-line contour shift with compact-height test profiles. -/
theorem HasRightHalfPlanePoleProfile.verticalLineIntegral_shift_of_polynomialGrowth
    {M : ℂ → ℂ} {cond : Prop} (hp : HasRightHalfPlanePoleProfile M cond) (hM : Meromorphic M)
    {b a : ℝ} (hb : 0 ≤ b) (hb₁ : b < 1) (h₁a : 1 < a)
    (hg : HasPolynomialGrowthOnVerticalStrip b a (rightHalfPlanePoleNumerator M))
    {n : ℕ} {source : V[1] → ℂ} {target : V[n] → ℂ}
    (hs : ContDiff ℝ (⊤ : ℕ∞) source) (hss : HasCompactSupport source)
    (ht : ContDiff ℝ (⊤ : ℕ∞) target) (hts : HasCompactSupport target) (d : Fin n → ℝ) :
    let W := blockSwapContourWeight source target (fun j => (d j : ℂ))
    let f := W * toMeromorphicNFOn M Set.univ
    I * verticalLineIntegral f a - I * verticalLineIntegral f b =
      (2 * Real.pi : ℂ) * I * (W 1 * rightHalfPlanePoleNumerator M 1) := by
  intro W f
  classical
  let g : ℂ → ℂ := W * rightHalfPlanePoleNumerator M
  let q : ℂ → ℂ := fun z => g z / (z - 1)
  have hba := hb₁.le.trans h₁a.le
  have hW : Differentiable ℂ W :=
    differentiable_blockSwapContourWeight hs.continuous hss ht.continuous hts _
  have hD {z : ℂ} (hz : 0 ≤ z.re) : DifferentiableAt ℂ g z :=
    (hW z).fun_mul (hp.analyticAt_numerator hM hz).differentiableAt
  obtain ⟨Cg, p, hg₀, hgBound⟩ := hg
  obtain ⟨Cw, hw₀, hwBound⟩ := blockSwapContourWeight_uniform_decay hs hss ht hts d b a (p + 2)
  let C := Cw * Cg
  have hC : 0 ≤ C := mul_nonneg hw₀ hg₀
  have hDecay (z : ℂ) (hz : z.re ∈ Icc b a) : ‖g z‖ ≤ C / (1 + |z.im|) ^ 2 := by
    let s := 1 + |z.im|
    have hs₀ : 0 < s := by dsimp [s]; positivity
    apply (le_div_iff₀ (pow_pos hs₀ _)).mpr
    change ‖W z * rightHalfPlanePoleNumerator M z‖ * s ^ 2 ≤ C
    rw [norm_mul]
    calc
      _ ≤ ‖W z‖ * (Cg * s ^ p) * s ^ 2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hgBound z hz) (norm_nonneg _)) (pow_nonneg hs₀.le _)
      _ = Cg * (s ^ (p + 2) * ‖W z‖) := by rw [pow_add]; ring
      _ ≤ C := by
        simpa only [C, mul_comm Cg Cw] using mul_le_mul_of_nonneg_left (hwBound z hz) hg₀
  have hBound (z : ℂ) (hz : z.re ∈ Icc b a) {δ : ℝ} (hδ : 0 < δ)
      (hδz : δ ≤ ‖z - 1‖) : ‖q z‖ ≤ (C / δ) / (1 + |z.im|) ^ 2 := by
    rw [show ‖q z‖ = ‖g z‖ / ‖z - 1‖ from norm_div _ _]
    calc
      _ ≤ C / (1 + |z.im|) ^ 2 / ‖z - 1‖ :=
        div_le_div_of_nonneg_right (hDecay z hz) (norm_nonneg _)
      _ ≤ C / (1 + |z.im|) ^ 2 / δ :=
        div_le_div_of_nonneg_left (by positivity) hδ hδz
      _ = _ := by ring
  have hV (c : ℝ) (hc : c ∈ Icc b a) (hn : c ≠ 1) :
      Integrable (fun t : ℝ => q (c + t * I)) := by
    have hδ : 0 < |c - 1| := abs_pos.mpr (sub_ne_zero.mpr hn)
    have hD' : Continuous (fun t : ℝ => q (c + t * I)) := by
      apply continuous_iff_continuousAt.mpr
      intro t
      have hne : (c : ℂ) + (t : ℂ) * I - 1 ≠ 0 := by
        intro he
        apply hn
        simpa using congrArg Complex.re (sub_eq_zero.mp he)
      have hSub : ContinuousAt (fun z : ℂ => z - 1) ((c : ℂ) + (t : ℂ) * I) :=
        (continuous_id.sub continuous_const).continuousAt
      have hArg : ContinuousAt (fun x : ℝ => (c : ℂ) + (x : ℂ) * I) t :=
        (continuous_const.add (continuous_ofReal.mul_const I)).continuousAt
      have hq : ContinuousAt q ((c : ℂ) + (t : ℂ) * I) :=
        (hD (by simpa using hb.trans hc.1)).continuousAt.div hSub hne
      exact hq.comp_of_eq hArg rfl
    have hint : Integrable (fun t : ℝ => (1 + ‖t‖) ^ (-(2 : ℝ))) volume :=
      integrable_one_add_norm (by simp)
    apply (hint.const_mul (C / |c - 1|)).mono' hD'.aestronglyMeasurable
    filter_upwards with t
    have hz : ((c : ℂ) + (t : ℂ) * I).re ∈ Icc b a := by simpa using hc
    have hd : |c - 1| ≤ ‖(c : ℂ) + (t : ℂ) * I - 1‖ := by
      simpa using Complex.abs_re_le_norm ((c : ℂ) + (t : ℂ) * I - 1)
    simpa [Real.norm_eq_abs, Real.rpow_neg (by positivity : 0 ≤ 1 + |t|),
      Real.rpow_natCast, div_eq_mul_inv] using hBound _ hz hδ hd
  have hlim : Tendsto (fun T : ℝ => C / (1 + T) ^ 2) atTop (𝓝 0) :=
    ((tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp
      (tendsto_const_nhds.add_atTop tendsto_id)).const_div_atTop C
  have hH (h : ℝ → ℝ) (hh : ∀ T, 0 ≤ T → |h T| = T) :
      Tendsto (fun T => ∫ x : ℝ in b..a, q ((x : ℂ) + (h T : ℂ) * I)) atTop (𝓝 0) := by
    apply tendsto_horizontalIntegral_zero h hlim
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT x hx
    rw [min_eq_left hba, max_eq_right hba] at hx
    have hz : ((x : ℂ) + (h T : ℂ) * I).re ∈ Icc b a := by simpa using hx
    have hd : 1 ≤ ‖(x : ℂ) + (h T : ℂ) * I - 1‖ := by
      apply hT.trans
      simpa [hh T (zero_le_one.trans hT)] using
        Complex.abs_im_le_norm ((x : ℂ) + (h T : ℂ) * I - 1)
    simpa [hh T (zero_le_one.trans hT)] using hBound _ hz zero_lt_one hd
  have hbot := hH (fun T => -T) (fun T hT => by simp [abs_of_nonneg hT])
  have htop := hH id (fun T hT => abs_of_nonneg hT)
  have hshift := verticalLineIntegral_sub_eq_residues ({1} : Finset ℂ) g hba
    (by simpa using And.intro hb₁ h₁a)
    (fun z hz => (hD (hb.trans hz.1.1)).differentiableWithinAt)
    (by simpa [q] using hV a ⟨hba, le_rfl⟩ h₁a.ne')
    (by simpa [q] using hV b ⟨le_rfl, hba⟩ hb₁.ne)
    (by simpa [q] using hbot) (by simpa [q] using htop)
  have hshift' : I * verticalLineIntegral q a - I * verticalLineIntegral q b =
      (2 * Real.pi : ℂ) * I * g 1 := by
    simpa [q, simplePoleCoefficient] using hshift
  have hEq (c : ℝ) (hc : 0 ≤ c) (hn : c ≠ 1) :
      verticalLineIntegral q c = verticalLineIntegral f c := by
    apply integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    have hne : (c : ℂ) + (t : ℂ) * I ≠ 1 := fun h =>
      hn (by simpa using congrArg Complex.re h)
    simp only [q, g, f, Pi.mul_apply, mul_div_assoc,
      hp.numerator_div_sub_one hM (by simpa using hc) hne]
  rwa [hEq a (hb.trans hba) h₁a.ne', hEq b hb hb₁.ne] at hshift'

end Langlands.Global.CuspidalPairEisenstein
