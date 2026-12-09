import Langlands.Analysis.SphericalConvolutionPowers
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! # Hölder bounds for the moments of convolution powers -/

noncomputable section

open Function MeasureTheory Set
open scoped CompactlySupported

set_option autoImplicit false

namespace Langlands.Analysis

private theorem integral_mul_le_interpolated {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ] (f : C_c(X, ℝ)) (hf : ∀ x, 0 ≤ f x)
    {u : X → ℝ} (hu : Continuous u) (hu₀ : ∀ x, 0 ≤ u x)
    {p : ℝ} (hp : 2 < p) (hup : MemLp u (ENNReal.ofReal p) μ) :
    ∫ x, f x * u x ∂μ ≤
      (∫ x, f x ∂μ) ^ (1 - 2 / p) * (∫ x, f x ^ 2 ∂μ) ^ (1 / p) *
        (∫ x, u x ^ p ∂μ) ^ (1 / p) := by
  have hp₀ : 0 < p := by linarith
  let b := 2 / p
  let a := 1 - b
  let q := a⁻¹
  let r := p / 2
  have hb : 0 < b := div_pos (by norm_num) hp₀
  have ha : 0 < a := sub_pos.mpr ((div_lt_one hp₀).mpr hp)
  have hr : 0 < r := div_pos hp₀ (by norm_num)
  have hr_inv : r⁻¹ = b := by simp [r, b, inv_div]
  have hq_inv : q⁻¹ = a := inv_inv a
  have hqr : q.HolderConjugate r := by
    have hab : a + b = 1 := sub_add_cancel 1 b
    have hb_inv : b⁻¹ = r := by rw [← hr_inv, inv_inv]
    simpa only [hb_inv] using Real.HolderConjugate.inv_inv ha hb hab
  let A (x : X) := f x ^ a
  let B (x : X) := f x ^ b * u x
  let U (x : X) := u x ^ r
  have hfc (s : ℝ) (hs : 0 < s) : HasCompactSupport (fun x => f x ^ s) := by
    have hsupp : support (fun x => f x ^ s) = support f := by
      ext x
      simp [mem_support, Real.rpow_eq_zero (hf x) hs.ne']
    change IsCompact (closure (support (fun x => f x ^ s)))
    rw [hsupp]
    exact f.hasCompactSupport
  have hA : MemLp A (ENNReal.ofReal q) μ :=
    (f.continuous.rpow_const (fun _ => Or.inr ha.le)).memLp_of_hasCompactSupport (hfc a ha)
  have hB : MemLp B (ENNReal.ofReal r) μ :=
    ((f.continuous.rpow_const (fun _ => Or.inr hb.le)).mul hu).memLp_of_hasCompactSupport
      (hfc b hb).mul_right
  have hU₀ (x : X) : 0 ≤ U x := Real.rpow_nonneg (hu₀ x) _
  have hU_pow (x : X) : U x ^ (2 : ℝ) = u x ^ p := by
    dsimp [U, r]
    rw [← Real.rpow_mul (hu₀ x), div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  have hU : MemLp U (ENNReal.ofReal 2) μ := by
    have hci : Continuous U := hu.rpow_const fun _ => Or.inr hr.le
    apply (integrable_norm_rpow_iff hci.aestronglyMeasurable (by norm_num) (by simp)).mp
    have hi := hup.integrable_norm_rpow (by simp [hp₀]) (by simp)
    simp only [ENNReal.toReal_ofReal hp₀.le] at hi
    rw [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2)]
    convert hi using 1
    funext x
    rw [Real.norm_of_nonneg (hU₀ x), hU_pow, Real.norm_of_nonneg (hu₀ x)]
  have h2 : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr (by norm_num)
  have hfirst := integral_mul_le_Lp_mul_Lq_of_nonneg hqr
    (ae_of_all μ fun x => Real.rpow_nonneg (hf x) a)
    (ae_of_all μ fun x => mul_nonneg (Real.rpow_nonneg (hf x) b) (hu₀ x)) hA hB
  have hsecond := integral_mul_le_Lp_mul_Lq_of_nonneg h2
    (ae_of_all μ hf) (ae_of_all μ hU₀) (f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport) hU
  simp_rw [hU_pow, Real.rpow_two] at hsecond
  have hApow (x : X) : A x ^ q = f x := Real.rpow_rpow_inv (hf x) ha.ne'
  have hBpow (x : X) : B x ^ r = f x * U x := by
    change (f x ^ b * u x) ^ r = f x * u x ^ r
    rw [Real.mul_rpow (Real.rpow_nonneg (hf x) _) (hu₀ x)]
    congr 1
    rw [← hr_inv, Real.rpow_inv_rpow (hf x) hr.ne']
  have h1int : 0 ≤ ∫ x, f x ∂μ := integral_nonneg hf
  have h2int : 0 ≤ ∫ x, f x ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg (f x)
  have hpint : 0 ≤ ∫ x, u x ^ p ∂μ := integral_nonneg fun x => Real.rpow_nonneg (hu₀ x) _
  calc
    _ = ∫ x, A x * B x ∂μ := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp [A, B]
      rw [← mul_assoc, ← Real.rpow_add_of_nonneg (hf x) ha.le hb.le, sub_add_cancel, Real.rpow_one]
    _ ≤ (∫ x, A x ^ q ∂μ) ^ (1 / q) * (∫ x, B x ^ r ∂μ) ^ (1 / r) := hfirst
    _ = (∫ x, f x ∂μ) ^ a * (∫ x, f x * U x ∂μ) ^ b := by
      simp_rw [hApow, hBpow, one_div, hq_inv, hr_inv]
    _ ≤ (∫ x, f x ∂μ) ^ a *
        ((∫ x, f x ^ 2 ∂μ) ^ ((1 : ℝ) / 2) * (∫ x, u x ^ p ∂μ) ^ ((1 : ℝ) / 2)) ^ b := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg h1int _)
      exact Real.rpow_le_rpow (integral_nonneg fun x => mul_nonneg (hf x) (hU₀ x)) hsecond hb.le
    _ = _ := by
      rw [Real.mul_rpow (Real.rpow_nonneg h2int _) (Real.rpow_nonneg hpint _),
        ← Real.rpow_mul h2int, ← Real.rpow_mul hpint, mul_assoc]
      have h : (1 : ℝ) / 2 * b = 1 / p := by dsimp [b]; ring
      rw [h]

private theorem pow_rpow_comm {x : ℝ} (hx : 0 ≤ x) {n : ℕ} {a : ℝ} :
    (x ^ n) ^ a = (x ^ a) ^ n := by
  rw [← Real.rpow_natCast_mul hx, mul_comm, Real.rpow_mul_natCast hx]

universe v

/-- Geometric growth of the pairings of convolution powers with an `Lᵖ` coefficient. -/
def SphericalConvolutionMomentsStatement : Prop :=
  ∀ (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ] [SigmaFinite μ]
    [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
    (K : Subgroup G) [MeasurableSpace K] [CompactSpace K] [BorelSpace K]
    (ν : Measure K) [IsProbabilityMeasure ν] (φ : G → ℝ),
    Continuous φ → HasSphericalProduct ν φ → (∀ x, 0 < φ x) → (∀ x, φ x⁻¹ = φ x) →
    ∀ (f : C_c(G, ℝ)), (∀ x, 0 ≤ f x) →
      (∀ (k : K) x, f ((k : G) * x) = f x) →
      (∀ (k : K) x, f (x * (k : G)) = f x) →
      0 < (∫ x, f x * φ x ∂μ) →
      ∀ (p : ℝ), 2 < p → ∀ (u : G → ℝ),
        Continuous u → (∀ x, 0 ≤ u x) → MemLp u (ENNReal.ofReal p) μ →
        ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ,
          (∫ x, compactlySupportedMulConvolutionPowers μ f n x * u x ∂μ) ≤
            D * ((∫ x, f x ∂μ) ^ (1 - 2 / p) * (∫ x, f x * φ x ∂μ) ^ (2 / p)) ^ (n + 1)

theorem sphericalConvolutionMoments : SphericalConvolutionMomentsStatement.{v} := by
  intro G _ _ _ _ _ _ _ μ _ _ _ _ K _ _ _ ν _ φ hφ hprod hpos hinv f hf hleft hright hc
    p hp u hu hu₀ hup
  let c := ∫ x, f x * φ x ∂μ
  let M := ∫ x, f x ∂μ
  let U := ∫ x, u x ^ p ∂μ
  have hM : 0 ≤ M := integral_nonneg hf
  have hU : 0 ≤ U := integral_nonneg fun x => Real.rpow_nonneg (hu₀ x) _
  have hp₀ : 0 ≤ 1 / p := one_div_nonneg.mpr (by linarith)
  obtain ⟨C, hC, hbound⟩ := exists_integral_sq_convolutionPowers_le μ hφ hprod f hf
    hleft hright hpos hinv
  have hCc : 0 ≤ C / c := div_nonneg hC hc.le
  refine ⟨(C / c) ^ (1 / p) * U ^ (1 / p),
    mul_nonneg (Real.rpow_nonneg hCc _) (Real.rpow_nonneg hU _), fun n => ?_⟩
  let g := compactlySupportedMulConvolutionPowers μ f n
  have hgn := nonneg_compactlySupportedMulConvolutionPowers μ f hf n
  have hg2 : 0 ≤ ∫ x, g x ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg (g x)
  have hcalc := integral_mul_le_interpolated (μ := μ) g hgn hu hu₀ hp hup
  have hmass : (∫ x, g x ∂μ) = M ^ (n + 1) := integral_compactlySupportedMulConvolutionPowers μ f n
  rw [hmass] at hcalc
  refine hcalc.trans ?_
  change (M ^ (n + 1)) ^ (1 - 2 / p) * (∫ x, g x ^ 2 ∂μ) ^ (1 / p) * U ^ (1 / p) ≤
    ((C / c) ^ (1 / p) * U ^ (1 / p)) * (M ^ (1 - 2 / p) * c ^ (2 / p)) ^ (n + 1)
  have hc' : c ≠ 0 := hc.ne'
  have hscale : C * c ^ (2 * n + 1) = C / c * (c ^ 2) ^ (n + 1) := by
    rw [← pow_mul, show 2 * (n + 1) = (2 * n + 1) + 1 by omega, pow_succ]
    field_simp [hc']
    rw [show 2 * n + 1 + 1 = 2 * n + 2 by omega, pow_add, mul_assoc]
  have hpow : (c ^ 2) ^ (1 / p) = c ^ (2 / p) := by
    rw [← Real.rpow_natCast_mul hc.le 2]
    norm_num [div_eq_mul_inv]
    rfl
  calc
    _ ≤ (M ^ (n + 1)) ^ (1 - 2 / p) * (C * c ^ (2 * n + 1)) ^ (1 / p) * U ^ (1 / p) := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hU _)
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (pow_nonneg hM _) _)
      exact Real.rpow_le_rpow hg2 (hbound n) hp₀
    _ = _ := by
      rw [hscale, Real.mul_rpow hCc (pow_nonneg (sq_nonneg c) _), pow_rpow_comm hM,
        pow_rpow_comm (sq_nonneg c), hpow, mul_pow]
      ring

end Langlands.Analysis
