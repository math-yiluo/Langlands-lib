import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic

/-! # The transverse boundary condition for the rank-one radial equation -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set
open scoped Interval

namespace Langlands.Analysis

/-- In the invariant quadratic coordinate, this is the formal transpose of
`4q ∂² + 6 ∂` acting on the test. -/
def rankOneRadialTranspose (φ : ℝ → ℂ) (q : ℝ) : ℂ :=
  4 * (q : ℂ) * deriv (deriv φ) q + 2 * deriv φ q

private theorem hasDerivAt_signedSquare (s t : ℝ) :
    HasDerivAt (fun x : ℝ => s * x ^ 2) (2 * s * t) t := by
  convert ((hasDerivAt_id t).pow 2).const_mul s using 1 <;>
    norm_num [mul_assoc, mul_comm, mul_left_comm]

private theorem deriv_comp_signedSquare (φ : ℝ → ℂ) (hφ : Differentiable ℝ φ) (s : ℝ) :
    deriv (φ ∘ (fun t => s * t ^ 2)) =
      fun t => ((2 * s * t : ℝ) : ℂ) * deriv φ (s * t ^ 2) := by
  funext t
  simpa only [Complex.real_smul] using
    ((hφ _).hasDerivAt.scomp t (hasDerivAt_signedSquare s t)).deriv

private theorem deriv_deriv_comp_signedSquare (φ : ℝ → ℂ) (hφ : ContDiff ℝ 2 φ)
    (s t : ℝ) :
    deriv (deriv (φ ∘ (fun x => s * x ^ 2))) t =
      ((2 * s : ℝ) : ℂ) * deriv φ (s * t ^ 2) +
        ((2 * s * t : ℝ) : ℂ) ^ 2 * deriv (deriv φ) (s * t ^ 2) := by
  rw [deriv_comp_signedSquare φ (hφ.differentiable (by norm_num))]
  have hlin : HasDerivAt (fun x : ℝ => ((2 * s * x : ℝ) : ℂ)) ((2 * s : ℝ) : ℂ) t := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul (2 * s)).ofReal_comp
  have hcmp := ((hφ.differentiable_deriv_two _).hasDerivAt.scomp t (hasDerivAt_signedSquare s t))
  have h := (hlin.mul hcmp).deriv
  change deriv (fun x => ((2 * s * x : ℝ) : ℂ) * deriv φ (s * x ^ 2)) t = _ at h
  rw [h, Complex.real_smul, Function.comp_apply]
  ring

private theorem rankOneRadialTranspose_comp_signedSquare (φ : ℝ → ℂ)
    (hφ : ContDiff ℝ 2 φ) {s : ℝ} (hs : s = 1 ∨ s = -1) (t : ℝ) :
    deriv (deriv (φ ∘ (fun x => s * x ^ 2))) t =
      (s : ℂ) * rankOneRadialTranspose φ (s * t ^ 2) := by
  rw [deriv_deriv_comp_signedSquare φ hφ, rankOneRadialTranspose]
  push_cast
  rcases hs with rfl | rfl <;> push_cast <;> ring

private theorem integral_radial_green {r : ℝ}
    (F ψ : ℝ → ℂ) (hF : ContDiff ℝ 2 F) (hψ : ContDiff ℝ 2 ψ)
    (hψr : ψ r = 0) (hψr' : deriv ψ r = 0) (hψ₀' : deriv ψ 0 = 0) :
    (∫ t in (0 : ℝ)..r, F t * deriv (deriv ψ) t - deriv (deriv F) t * ψ t) =
      deriv F 0 * ψ 0 := by
  let B (t : ℝ) := F t * deriv ψ t - deriv F t * ψ t
  have hB : ContDiff ℝ 1 B := ((hF.of_le (by norm_num)).mul hψ.deriv').sub
    (hF.deriv'.mul (hψ.of_le (by norm_num)))
  calc
    _ = ∫ t in (0 : ℝ)..r, deriv B t := by
      apply intervalIntegral.integral_congr
      intro t _
      have h := (((hF.differentiable (by norm_num) t).hasDerivAt.mul
        (hψ.differentiable_deriv_two t).hasDerivAt).sub
        ((hF.differentiable_deriv_two t).hasDerivAt.mul
          (hψ.differentiable (by norm_num) t).hasDerivAt)).deriv
      change deriv B t = _ at h
      rw [h]
      ring
    _ = B r - B 0 := intervalIntegral.integral_deriv_eq_sub
      (fun t _ => hB.differentiable (by norm_num) t)
      (hB.continuous_deriv_one.intervalIntegrable _ _)
    _ = _ := by simp [B, hψr, hψr', hψ₀']

/-- Integral of the discrepancy in the ordinary equation against a test
pulled back from the quadratic coordinate. -/
def rankOneRadialBoundaryError (s r : ℝ) (G φ : ℝ → ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..r, G t * φ (s * t ^ 2)

/-- Green's formula with a continuous error in the half-line equation. -/
theorem integral_rankOneRadialTranspose_with_error {r : ℝ} (hr : 0 < r)
    (θ rhs φ F : ℝ → ℂ) (hφ : ContDiff ℝ 2 φ) (hF : ContDiff ℝ 2 F)
    {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hθ : ∀ t ∈ Ioo 0 r, (t : ℂ) * θ (s * t ^ 2) = F t)
    (G : ℝ → ℂ) (hG : Continuous G)
    (hODE : ∀ t ∈ Ioo 0 r, deriv (deriv F) t = (s : ℂ) * ((t : ℂ) * rhs (s * t ^ 2)) + G t)
    (hφr : φ (s * r ^ 2) = 0) (hφr' : deriv φ (s * r ^ 2) = 0) :
    (∫ q in (0 : ℝ)..(s * r ^ 2), θ q * rankOneRadialTranspose φ q - rhs q * φ q) =
      2 * (deriv F 0 * φ 0 + rankOneRadialBoundaryError s r G φ) := by
  let a (t : ℝ) := s * t ^ 2
  let ψ := φ ∘ a
  have ha : ContDiff ℝ 2 a := contDiff_const.mul (contDiff_id.pow 2)
  have hψ : ContDiff ℝ 2 ψ := hφ.comp ha
  have hψr : ψ r = 0 := hφr
  have hψ' : deriv ψ = fun t => ((2 * s * t : ℝ) : ℂ) * deriv φ (s * t ^ 2) :=
    deriv_comp_signedSquare φ (hφ.differentiable (by norm_num)) s
  have hψr' : deriv ψ r = 0 := by simp [hψ', hφr']
  have hψ₀' : deriv ψ 0 = 0 := by simp [hψ']
  have hψ₀ : ψ 0 = φ 0 := by simp [ψ, a]
  let A (q : ℝ) := θ q * rankOneRadialTranspose φ q - rhs q * φ q
  have hSub : (∫ t in (0 : ℝ)..r, (2 * s * t) • A (a t)) =
      ∫ q in (0 : ℝ)..(s * r ^ 2), A q := by
    have hdiff : ∀ t ∈ Ioo (min 0 r) (max 0 r), HasDerivAt a (2 * s * t) t :=
      fun t _ => hasDerivAt_signedSquare s t
    have h0 : a 0 = 0 := by simp [a]
    calc
      _ = ∫ q in a 0..a r, A q := by
        rcases hs with h | h
        · apply intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg (g := A)
            ha.continuous.continuousOn hdiff
          rw [min_eq_left hr.le, max_eq_right hr.le, h]
          intro t ht
          exact mul_nonneg (by norm_num) ht.1.le
        · apply intervalIntegral.integral_deriv_smul_comp_of_deriv_nonpos (g := A)
            ha.continuous.continuousOn hdiff
          rw [min_eq_left hr.le, max_eq_right hr.le, h]
          intro t ht
          exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) ht.1.le
      _ = _ := by rw [h0]
  calc
    _ = ∫ t in (0 : ℝ)..r, (2 * s * t) • A (a t) := hSub.symm
    _ = ∫ t in (0 : ℝ)..r, 2 * (F t * deriv (deriv ψ) t - deriv (deriv F) t * ψ t +
        G t * ψ t) := by
      apply intervalIntegral.integral_congr_uIoo
      intro t ht
      rw [uIoo_of_le hr.le] at ht
      have h := rankOneRadialTranspose_comp_signedSquare φ hφ hs t
      change deriv (deriv ψ) t = (s : ℂ) * rankOneRadialTranspose φ (a t) at h
      change (2 * s * t) • A (a t) =
        2 * (F t * deriv (deriv ψ) t - deriv (deriv F) t * ψ t + G t * ψ t)
      rw [h, ← hθ t ht, hODE t ht, Complex.real_smul]
      dsimp [A, ψ, a]
      push_cast
      ring
    _ = _ := by
      have hi := ((hF.continuous.mul hψ.deriv'.continuous_deriv_one).sub
        (hF.deriv'.continuous_deriv_one.mul hψ.continuous)).intervalIntegrable (μ := volume) 0 r
      erw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi
        ((hG.mul hψ.continuous).intervalIntegrable 0 r), integral_radial_green F ψ hF hψ
        hψr hψr' hψ₀', hψ₀]
      rfl

private theorem integral_radialTranspose_on_half {r : ℝ} (hr : 0 < r)
    (θ rhs φ F : ℝ → ℂ) (hφ : ContDiff ℝ 2 φ) (hF : ContDiff ℝ 2 F)
    {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hθ : ∀ t ∈ Ioo 0 r, (t : ℂ) * θ (s * t ^ 2) = F t)
    (hODE : ∀ t ∈ Ioo 0 r, deriv (deriv F) t = (s : ℂ) * ((t : ℂ) * rhs (s * t ^ 2)))
    (hφr : φ (s * r ^ 2) = 0) (hφr' : deriv φ (s * r ^ 2) = 0) :
    (∫ q in (0 : ℝ)..(s * r ^ 2), θ q * rankOneRadialTranspose φ q - rhs q * φ q) =
      2 * (deriv F 0 * φ 0) := by
  simpa [rankOneRadialBoundaryError] using integral_rankOneRadialTranspose_with_error
    hr θ rhs φ F hφ hF hs hθ (fun _ => 0) continuous_const
    (fun t ht => by rw [hODE t ht, add_zero]) hφr hφr'

/-- A weak radial equation through the zero of the invariant quadratic coordinate
matches the first derivatives of the normalized densities in the two square-root
coordinates. The weak equation is tested by a function nonzero at the boundary. -/
theorem deriv_eq_of_rankOneRadialTranspose {r : ℝ} (hr : 0 < r)
    (θ rhs φ Fpos Fneg : ℝ → ℂ) (hφ : ContDiff ℝ 2 φ) (hFpos : ContDiff ℝ 2 Fpos)
    (hFneg : ContDiff ℝ 2 Fneg)
    (hpos : ∀ t ∈ Ioo 0 r, (t : ℂ) * θ (t ^ 2) = Fpos t)
    (hneg : ∀ t ∈ Ioo 0 r, (t : ℂ) * θ (-(t ^ 2)) = Fneg t)
    (hODEpos : ∀ t ∈ Ioo 0 r, deriv (deriv Fpos) t = (t : ℂ) * rhs (t ^ 2))
    (hODEneg : ∀ t ∈ Ioo 0 r, deriv (deriv Fneg) t = -((t : ℂ) * rhs (-(t ^ 2))))
    (hφ₀ : φ 0 ≠ 0) (hφpos : φ (r ^ 2) = 0) (hφneg : φ (-(r ^ 2)) = 0)
    (hφpos' : deriv φ (r ^ 2) = 0) (hφneg' : deriv φ (-(r ^ 2)) = 0)
    (hi : IntervalIntegrable (fun q => θ q * rankOneRadialTranspose φ q - rhs q * φ q)
      volume (-(r ^ 2)) (r ^ 2))
    (hweak : (∫ q in (-(r ^ 2))..(r ^ 2), θ q * rankOneRadialTranspose φ q - rhs q * φ q) = 0) :
    deriv Fpos 0 = deriv Fneg 0 := by
  have hp := integral_radialTranspose_on_half hr θ rhs φ Fpos hφ hFpos (s := 1) (Or.inl rfl)
    (by simpa only [one_mul] using hpos)
    (by simpa only [Complex.ofReal_one, one_mul] using hODEpos)
    (by simpa only [one_mul] using hφpos) (by simpa only [one_mul] using hφpos')
  have hn := integral_radialTranspose_on_half hr θ rhs φ Fneg hφ hFneg (s := -1) (Or.inr rfl)
    (by simpa only [neg_one_mul] using hneg)
    (by simpa only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul] using hODEneg)
    (by simpa only [neg_one_mul] using hφneg) (by simpa only [neg_one_mul] using hφneg')
  simp only [one_mul] at hp
  simp only [neg_one_mul] at hn
  have hmem : (0 : ℝ) ∈ [[-(r ^ 2), r ^ 2]] := by
    rw [uIcc_of_le (by linarith [sq_nonneg r])]
    exact ⟨neg_nonpos.mpr (sq_nonneg r), sq_nonneg r⟩
  have hileg := hi.mono_set (uIcc_subset_uIcc_left hmem)
  have hireg := hi.mono_set (uIcc_subset_uIcc_right hmem)
  have he := intervalIntegral.integral_add_adjacent_intervals hileg hireg
  rw [intervalIntegral.integral_symm 0 (-(r ^ 2)), hn, hp, hweak] at he
  apply mul_right_cancel₀ hφ₀
  linear_combination he / 2

open Filter Topology

theorem norm_rankOneRadialBoundaryError_le {r R M : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    {G φ : ℝ → ℂ} (hG : ∀ t ∈ Icc 0 R, ‖G t‖ ≤ M) (hφ : ∀ q, ‖φ q‖ ≤ 1) (s : ℝ) :
    ‖rankOneRadialBoundaryError s r G φ‖ ≤ M * r := by
  have h : ∀ t ∈ Ι 0 r, ‖G t * φ (s * t ^ 2)‖ ≤ M := by
    rw [uIoc_of_le hr.le]
    intro t ht
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hφ _)).trans
      (hG t ⟨ht.1.le, ht.2.trans hrR⟩)
  simpa only [rankOneRadialBoundaryError, sub_zero, abs_of_pos hr] using intervalIntegral.norm_integral_le_of_norm_le_const h

/-- Weak equations against bounded bumps on arbitrarily small intervals
force derivative matching when both normalized densities are twice continuously
differentiable and the two normalized sources are continuous. -/
theorem deriv_eq_of_rankOneRadialWeak {R : ℝ} (hR : 0 < R)
    (θ rhs Fpos Fneg Hpos Hneg : ℝ → ℂ)
    (hp : ContDiff ℝ 2 Fpos) (hn : ContDiff ℝ 2 Fneg)
    (hHp : Continuous Hpos) (hHn : Continuous Hneg)
    (hpos : ∀ t ∈ Ioo 0 R, (t : ℂ) * θ (t ^ 2) = Fpos t)
    (hneg : ∀ t ∈ Ioo 0 R, (t : ℂ) * θ (-(t ^ 2)) = Fneg t)
    (hsp : ∀ t ∈ Ioo 0 R, (t : ℂ) * rhs (t ^ 2) = Hpos t)
    (hsn : ∀ t ∈ Ioo 0 R, (t : ℂ) * rhs (-(t ^ 2)) = Hneg t)
    (hw : ∀ r ∈ Ioo 0 R, ∃ φ : ℝ → ℂ, ContDiff ℝ 2 φ ∧ (∀ q, ‖φ q‖ ≤ 1) ∧
      φ 0 = 1 ∧ φ (r ^ 2) = 0 ∧ φ (-(r ^ 2)) = 0 ∧
      deriv φ (r ^ 2) = 0 ∧ deriv φ (-(r ^ 2)) = 0 ∧
      IntervalIntegrable (fun q => θ q * rankOneRadialTranspose φ q - rhs q * φ q)
        volume (-(r ^ 2)) (r ^ 2) ∧
      (∫ q in (-(r ^ 2))..(r ^ 2), θ q * rankOneRadialTranspose φ q - rhs q * φ q) = 0) :
    deriv Fpos 0 = deriv Fneg 0 := by
  let P := deriv (deriv Fpos) - Hpos
  let N := deriv (deriv Fneg) + Hneg
  have hP : Continuous P := hp.deriv'.continuous_deriv_one.sub hHp
  have hN : Continuous N := hn.deriv'.continuous_deriv_one.add hHn
  obtain ⟨A, hA⟩ := (isCompact_Icc (a := 0) (b := R)).exists_bound_of_continuousOn hP.continuousOn
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := 0) (b := R)).exists_bound_of_continuousOn hN.continuousOn
  have lim : Tendsto (fun r : ℝ => B * r + A * r) (𝓝[>] 0) (𝓝 0) := by
    simpa using! (((continuous_const (y := B)).mul continuous_id).add
      ((continuous_const (y := A)).mul continuous_id)).continuousWithinAt
      (x := (0 : ℝ)) (s := Ioi 0) |>.tendsto
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  apply le_of_tendsto_of_tendsto tendsto_const_nhds lim
  filter_upwards [Ioo_mem_nhdsGT hR] with r hr
  obtain ⟨φ, hφ, hbound, h0, h1, h2, hd1, hd2, hi, he⟩ := hw r hr
  have sub : Ioo 0 r ⊆ Ioo 0 R := Ioo_subset_Ioo le_rfl hr.2.le
  have ep := integral_rankOneRadialTranspose_with_error hr.1 θ rhs φ Fpos hφ hp
    (s := 1) (Or.inl rfl) (fun t ht => by rw [one_mul, hpos t (sub ht)]) P hP
    (fun t ht => by simp [P, hsp t (sub ht)]) (by simpa) (by simpa)
  have en := integral_rankOneRadialTranspose_with_error hr.1 θ rhs φ Fneg hφ hn
    (s := -1) (Or.inr rfl) (fun t ht => by rw [neg_one_mul, hneg t (sub ht)]) N hN
    (fun t ht => by simp [N, hsn t (sub ht)]) (by simpa) (by simpa)
  simp only [one_mul, h0, mul_one] at ep
  simp only [neg_one_mul, h0, mul_one] at en
  have hm : (0 : ℝ) ∈ [[-(r ^ 2), r ^ 2]] := by
    rw [uIcc_of_le (by linarith [sq_nonneg r])]
    exact ⟨neg_nonpos.mpr (sq_nonneg r), sq_nonneg r⟩
  have eq := intervalIntegral.integral_add_adjacent_intervals
    (hi.mono_set (uIcc_subset_uIcc_left hm)) (hi.mono_set (uIcc_subset_uIcc_right hm))
  rw [intervalIntegral.integral_symm 0 (-(r ^ 2)), en, ep, he] at eq
  have hdiff : deriv Fpos 0 - deriv Fneg 0 =
      rankOneRadialBoundaryError (-1) r N φ - rankOneRadialBoundaryError 1 r P φ := by
    linear_combination eq / 2
  rw [hdiff]
  exact (norm_sub_le _ _).trans (add_le_add
    (norm_rankOneRadialBoundaryError_le hr.1 hr.2.le hB hbound _)
    (norm_rankOneRadialBoundaryError_le hr.1 hr.2.le hA hbound _))

end Langlands.Analysis
