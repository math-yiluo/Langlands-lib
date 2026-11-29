import Langlands.Representation.Archimedean.RealReverseInduced

/-!
# Growth of matrix coefficients along the central scaling of a standard Levi subgroup

Let `Q` be the standard parabolic subgroup of `GL_N(ℝ)` with diagonal blocks of sizes
`sz_0, …, sz_{c-1}` and, for `s > 0`, `d_s = diag(s^{cls p})` its central scaling. Let `c(s)`
be the value at `d_s` of the character of the dual principal series of a signed power `χ` with
exponents `e`. For every `s > 0`, `|c(s)| = s^{∑_p cls(p) (−Re e_p + (N − 1)/2 − p)}`
(`norm_scaleChar`).

For a list `ds` of real blocks satisfying the exponent conditions of the limit along `Q`, `u`
in the `O(N)`-finite dual principal series and `h` in the `O(N)`-finite standard module of
`ds`, let `M(s) = ∫_{O(N)} u(κ d_s) h(κ) dκ`. The results below concern the natural scales
`s = n + 1` with `n : ℕ` tending to infinity. Then `c(n+1)⁻¹ M(n+1)` converges to a positive
multiple of the limit pairing `Θ(u, h) = RealLeviPairing.theta (slots ds N) u h`
(`tendsto_scaled`). Consequently, for all large `n`, `|M(n+1)|` is at most a multiple of
`|c(n+1)|` (`exists_upper`), and, when `Θ(u, h) ≠ 0`, at least a positive multiple of it
(`exists_lower`).
-/

noncomputable section

open MeasureTheory Matrix Filter Topology

open scoped Matrix.Norms.Operator

namespace Langlands.Archimedean

open Langlands.GeneralLinear Langlands.LocalFactor.Archimedean

set_option autoImplicit false

set_option backward.isDefEq.respectTransparency false

namespace RealLanglandsDominance

open RealInducedBlockBound RealInducedTorusCore RealLeviChart GramFormula RealLeviTorus
  RealLeviLimit RealParabolicLimitValue RealInducedStandardBound
open RealPrincipalSeriesDuality PartialJacquet RealStrictCharacterLanglandsQuotient

attribute [local instance] measurableSpaceK

local instance borelSpaceK_da (n : ℕ) : BorelSpace (unitaryCompact ℝ n) := ⟨rfl⟩

variable {c : ℕ} {sz : Fin c → ℕ}

/-- The value `c(s)` at `d_s = diag(s^{cls p})` of the character of the dual principal series of
`χ`. -/
def scaleChar (sz : Fin c → ℕ) (χ : ℕ → ℝˣ → ℂ) {s : ℝ} (hs : 0 < s) : ℂ :=
  principalSeriesCharacter ℝ (∑ i, sz i) (dualChar χ)
    (fun p => Units.mk0 (scaleVec sz s p) (scaleVec_pos sz hs p).ne')

/-- The exponent of `s` in `|c(s)|` for the exponents `t`: `∑_p cls(p) (−t_p + (N − 1)/2 − p)`,
with `N = ∑ sz i`. -/
def scaleExponent (sz : Fin c → ℕ) (t : ℕ → ℝ) : ℝ :=
  ∑ p : Fin (∑ i, sz i), ((cls sz p : ℕ) : ℝ) *
    (-t p + (((∑ i, sz i : ℕ) : ℝ) - 1) / 2 - ((p : ℕ) : ℝ))

theorem norm_scaleChar {χ : ℕ → ℝˣ → ℂ} {e : ℕ → ℂ} (hχ : IsSignedPower χ e) {s : ℝ}
    (hs : 0 < s) :
    ‖scaleChar sz χ hs‖ = s ^ scaleExponent sz (fun l => (e l).re) := by
  rw [scaleChar, norm_principalSeriesCharacter hχ.dual, scaleExponent,
    Real.rpow_sum_of_pos hs]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [Units.val_mk0, abs_of_pos (scaleVec_pos sz hs p), scaleVec, ← Real.rpow_natCast,
    ← Real.rpow_mul hs.le, Complex.neg_re]

theorem scaleChar_ne_zero {χ : ℕ → ℝˣ → ℂ} {e : ℕ → ℂ} (hχ : IsSignedPower χ e) {s : ℝ}
    (hs : 0 < s) : scaleChar sz χ hs ≠ 0 := by
  rw [← norm_pos_iff, norm_scaleChar hχ hs]
  exact Real.rpow_pos_of_pos hs _

theorem torusMeasure_real_pos (r : ℕ) : 0 < (torusMeasure r).real Set.univ := by
  rw [measureReal_def, torusMeasure, Measure.pi_univ]
  refine ENNReal.toReal_pos (Finset.prod_ne_zero_iff.mpr fun _ _ => ?_)
    (ENNReal.prod_ne_top fun _ _ => ?_)
  · rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    exact (ENNReal.ofReal_pos.mpr (by linarith [Real.pi_pos])).ne'
  · rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top

theorem cast_add_one_pos (n : ℕ) : (0 : ℝ) < (n : ℝ) + 1 := Nat.cast_add_one_pos n

/-- **The scaled matrix coefficients converge.** Under the exponent conditions of the limit
along `Q`, `c(n+1)⁻¹ ∫_{O(N)} u(κ d_{n+1}) h(κ) dκ` converges to `K · Θ(u, h)` for some
`K > 0`. -/
theorem tendsto_scaled (hT1 : RealLeviChartIntegrableStatement)
    (hT3 : RealLeviParabolicIntegrationStatement) {ds : List RealBlock}
    (hN : realRank ds = ∑ i, sz i)
    (hanti : ∀ p q : Fin (∑ i, sz i), p ≤ q →
      realPositionBlockExponent ds q ≤ realPositionBlockExponent ds p)
    (hstrict : ∀ p q : Fin (∑ i, sz i), cls sz p < cls sz q →
      realPositionBlockExponent ds q < realPositionBlockExponent ds p)
    {u h : Langlands.GeneralLinear (∑ i, sz i) ℝ → ℂ}
    (hu : u ∈ kFiniteFunctions (principalSeries ℝ (∑ i, sz i)
      (dualChar (realPositionCharacter ds))) (unitaryCompact ℝ (∑ i, sz i)))
    (hh : h ∈ kFiniteFunctions (realStandardModule (∑ i, sz i) ds)
      (unitaryCompact ℝ (∑ i, sz i))) :
    ∃ K : ℝ, 0 < K ∧ Tendsto (fun n : ℕ =>
        (scaleChar sz (realPositionCharacter ds) (cast_add_one_pos n))⁻¹ *
          ∫ κ, u ((κ : Langlands.GeneralLinear (∑ i, sz i) ℝ) * scaleGL sz (cast_add_one_pos n)) *
            h κ ∂haarK (∑ i, sz i)) atTop
      (𝓝 ((K : ℂ) * RealLeviPairing.theta (slots ds (∑ i, sz i)) u h)) := by
  obtain ⟨C, hC, hform⟩ := exists_integral_torus_scale_eq hT1 hT3 c sz
  have hlim := tendsto_integral_scale hT1 hN hanti hstrict hu hh
  have hL := slots_cls_eq (sz := sz) hstrict
  set L := slots ds (∑ i, sz i) with hLdef
  set T := (torusMeasure L.length).real Set.univ with hTdef
  have hT : 0 < T := torusMeasure_real_pos _
  refine ⟨C / T, div_pos hC hT, ?_⟩
  have hC0 : (C : ℂ) ≠ 0 := by exact_mod_cast hC.ne'
  have hT0 : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  have heq : ∀ n : ℕ,
      (scaleChar sz (realPositionCharacter ds) (cast_add_one_pos n))⁻¹ *
          ∫ κ, u ((κ : Langlands.GeneralLinear (∑ i, sz i) ℝ) * scaleGL sz (cast_add_one_pos n)) *
            h κ ∂haarK (∑ i, sz i) =
        ((C / T : ℝ) : ℂ) * ∫ κ, (∫ X : Coord sz → ℝ, (∫ θ,
          u (torusElem L θ * (lowerGL sz (scaleCoord sz ((n : ℝ) + 1) X) * bdK sz κ)) *
          h (torusElem L θ * (lowerGL sz X * bdK sz κ)) ∂torusMeasure L.length))
          ∂Measure.pi (fun i => haarK (sz i)) := by
    intro n
    rw [hform (isSignedPower ds) hu.1 (realStandardModule_le_principalSeries _ ds hh.1) L hL
      (cast_add_one_pos n)]
    simp only [scaleChar, Complex.real_smul]
    push_cast
    field_simp
    rfl
  simp_rw [heq]
  exact hlim.const_mul _

/-- **Upper bound.** `|∫_{O(N)} u(κ d_{n+1}) h(κ) dκ| ≤ B |c(n+1)|` for large `n`. -/
theorem exists_upper (hT1 : RealLeviChartIntegrableStatement)
    (hT3 : RealLeviParabolicIntegrationStatement) {ds : List RealBlock}
    (hN : realRank ds = ∑ i, sz i)
    (hanti : ∀ p q : Fin (∑ i, sz i), p ≤ q →
      realPositionBlockExponent ds q ≤ realPositionBlockExponent ds p)
    (hstrict : ∀ p q : Fin (∑ i, sz i), cls sz p < cls sz q →
      realPositionBlockExponent ds q < realPositionBlockExponent ds p)
    {u h : Langlands.GeneralLinear (∑ i, sz i) ℝ → ℂ}
    (hu : u ∈ kFiniteFunctions (principalSeries ℝ (∑ i, sz i)
      (dualChar (realPositionCharacter ds))) (unitaryCompact ℝ (∑ i, sz i)))
    (hh : h ∈ kFiniteFunctions (realStandardModule (∑ i, sz i) ds)
      (unitaryCompact ℝ (∑ i, sz i))) :
    ∃ B : ℝ, ∀ᶠ n : ℕ in atTop,
      ‖∫ κ, u ((κ : Langlands.GeneralLinear (∑ i, sz i) ℝ) * scaleGL sz (cast_add_one_pos n)) *
          h κ ∂haarK (∑ i, sz i)‖ ≤
        B * ‖scaleChar sz (realPositionCharacter ds) (cast_add_one_pos n)‖ := by
  obtain ⟨K, -, hK⟩ := tendsto_scaled hT1 hT3 hN hanti hstrict hu hh
  refine ⟨‖(K : ℂ) * RealLeviPairing.theta (slots ds (∑ i, sz i)) u h‖ + 1, ?_⟩
  filter_upwards [hK.norm.eventually (gt_mem_nhds (lt_add_one _))] with n hn
  have hc := scaleChar_ne_zero (sz := sz) (isSignedPower ds) (cast_add_one_pos n)
  rw [norm_mul, norm_inv] at hn
  have hpos : 0 < ‖scaleChar sz (realPositionCharacter ds) (cast_add_one_pos n)‖ :=
    norm_pos_iff.mpr hc
  rw [inv_mul_lt_iff₀ hpos] at hn
  linarith

/-- **Lower bound.** If `Θ(u, h) ≠ 0`, then
`ε |c(n+1)| ≤ |∫_{O(N)} u(κ d_{n+1}) h(κ) dκ|` for large `n`, for some `ε > 0`. -/
theorem exists_lower (hT1 : RealLeviChartIntegrableStatement)
    (hT3 : RealLeviParabolicIntegrationStatement) {ds : List RealBlock}
    (hN : realRank ds = ∑ i, sz i)
    (hanti : ∀ p q : Fin (∑ i, sz i), p ≤ q →
      realPositionBlockExponent ds q ≤ realPositionBlockExponent ds p)
    (hstrict : ∀ p q : Fin (∑ i, sz i), cls sz p < cls sz q →
      realPositionBlockExponent ds q < realPositionBlockExponent ds p)
    {u h : Langlands.GeneralLinear (∑ i, sz i) ℝ → ℂ}
    (hu : u ∈ kFiniteFunctions (principalSeries ℝ (∑ i, sz i)
      (dualChar (realPositionCharacter ds))) (unitaryCompact ℝ (∑ i, sz i)))
    (hh : h ∈ kFiniteFunctions (realStandardModule (∑ i, sz i) ds)
      (unitaryCompact ℝ (∑ i, sz i)))
    (hθ : RealLeviPairing.theta (slots ds (∑ i, sz i)) u h ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop,
      ε * ‖scaleChar sz (realPositionCharacter ds) (cast_add_one_pos n)‖ ≤
        ‖∫ κ, u ((κ : Langlands.GeneralLinear (∑ i, sz i) ℝ) * scaleGL sz (cast_add_one_pos n)) *
          h κ ∂haarK (∑ i, sz i)‖ := by
  obtain ⟨K, hK0, hK⟩ := tendsto_scaled hT1 hT3 hN hanti hstrict hu hh
  set a := ‖(K : ℂ) * RealLeviPairing.theta (slots ds (∑ i, sz i)) u h‖ with ha
  have hpos : 0 < a := norm_pos_iff.mpr (mul_ne_zero (by exact_mod_cast hK0.ne') hθ)
  refine ⟨a / 2, by positivity, ?_⟩
  filter_upwards [hK.norm.eventually (lt_mem_nhds (half_lt_self hpos))] with n hn
  have hc := scaleChar_ne_zero (sz := sz) (isSignedPower ds) (cast_add_one_pos n)
  rw [norm_mul (scaleChar sz (realPositionCharacter ds) (cast_add_one_pos n))⁻¹, norm_inv] at hn
  have hcp : 0 < ‖scaleChar sz (realPositionCharacter ds) (cast_add_one_pos n)‖ :=
    norm_pos_iff.mpr hc
  rw [lt_inv_mul_iff₀ hcp] at hn
  calc a / 2 * ‖scaleChar sz (realPositionCharacter ds) (cast_add_one_pos n)‖
      = ‖scaleChar sz (realPositionCharacter ds) (cast_add_one_pos n)‖ * (a / 2) := mul_comm _ _
    _ ≤ _ := hn.le

end RealLanglandsDominance

end Langlands.Archimedean
