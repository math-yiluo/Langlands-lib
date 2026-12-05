import Langlands.Covering.KazhdanPatterson.KPRankOneComposite
import Langlands.Covering.KazhdanPatterson.KPUnitPowerMeasure

/-! # The one-variable integrals of the rank-one composite -/

noncomputable section

namespace Langlands.KazhdanPatterson

open MeasureTheory
open GeneralLinear.Iwasawa (IsUniformizingElement)
open Conductor.UnramifiedPrincipalSeries (ord valuation_eq_pow_ord ord_mul ord_zpow ord_eq_zero_iff
  ord_uniformizer)

universe u

section Weight

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} (η : Fˣ →* ℂˣ)

local notation "absF" => LocalField.residueNormalizedAbsoluteValue F
local notation "𝒱" => ValuativeRel.valuation F

/-- The value of the weight at `p` with `p wⁿ = 1`. -/
theorem kpPowerClassWeight_eq (hn0 : n ≠ 0) (hη : ∀ ζ : Fˣ, ζ ^ n = 1 → η ζ = 1) {p : F}
    {w : Fˣ} (hpw : p * (w : F) ^ n = 1) :
    kpPowerClassWeight n η p = (absF (w : F) : ℂ) ^ n * (η w : ℂ) := by
  classical
  have hex : ∃ w : Fˣ, p * (w : F) ^ n = 1 := ⟨w, hpw⟩
  rw [kpPowerClassWeight, dite_eq_left hex]
  set w' := hex.choose with hw'
  have hw'spec : p * (w' : F) ^ n = 1 := hex.choose_spec
  have hp : p ≠ 0 := left_ne_zero_of_mul_eq_one hpw
  have hratio : (w' / w) ^ n = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_div_eq_div_val, div_pow, Units.val_one]
    have h1 : (w' : F) ^ n = p⁻¹ := by rw [← mul_eq_one_iff_eq_inv₀ hp, mul_comm]; exact
      (mul_comm p _ ▸ hw'spec)
    have h2 : (w : F) ^ n = p⁻¹ := by rw [← mul_eq_one_iff_eq_inv₀ hp, mul_comm]; exact
      (mul_comm p _ ▸ hpw)
    rw [h1, h2, div_self (inv_ne_zero hp)]
  have habs := residueAbs_eq_one_of_pow_eq_one hn0
    (by rw [← Units.val_pow_eq_pow_val, hratio, Units.val_one] : ((w' / w : Fˣ) : F) ^ n = 1)
  have hchar := hη _ hratio
  have hw'eq : w' = (w' / w) * w := (div_mul_cancel w' w).symm
  rw [hw'eq, Units.val_mul, map_mul, habs, one_mul, map_mul, hchar, one_mul]

/-- The weight vanishes off the inverses of `n`-th powers. -/
theorem kpPowerClassWeight_eq_zero {p : F} (h : ¬ ∃ w : Fˣ, p * (w : F) ^ n = 1) :
    kpPowerClassWeight n η p = 0 := by
  classical
  rw [kpPowerClassWeight, dite_eq_right h]

/-- Scaling law: `G(cⁿ p) = |c|⁻ⁿ η(c)⁻¹ G(p)`. -/
theorem kpPowerClassWeight_pow_mul (hn0 : n ≠ 0) (hη : ∀ ζ : Fˣ, ζ ^ n = 1 → η ζ = 1)
    (c : Fˣ) (p : F) :
    kpPowerClassWeight n η ((c : F) ^ n * p) =
      ((absF (c : F) : ℂ) ^ n)⁻¹ * (η c : ℂ)⁻¹ * kpPowerClassWeight n η p := by
  by_cases h : ∃ w : Fˣ, p * (w : F) ^ n = 1
  · obtain ⟨w, hw⟩ := h
    have hcw : (c : F) ^ n * p * ((c⁻¹ * w : Fˣ) : F) ^ n = 1 := by
      rw [Units.val_mul, Units.val_inv_eq_inv_val, mul_pow, inv_pow]
      have hc : (c : F) ^ n ≠ 0 := pow_ne_zero _ c.ne_zero
      calc (c : F) ^ n * p * (((c : F) ^ n)⁻¹ * (w : F) ^ n)
          = ((c : F) ^ n * ((c : F) ^ n)⁻¹) * (p * (w : F) ^ n) := by ring
        _ = 1 := by rw [mul_inv_cancel₀ hc, hw, one_mul]
    rw [kpPowerClassWeight_eq η hn0 hη hcw, kpPowerClassWeight_eq η hn0 hη hw]
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀, map_inv]
    push_cast
    ring
  · have h' : ¬ ∃ w : Fˣ, (c : F) ^ n * p * (w : F) ^ n = 1 := by
      rintro ⟨w, hw⟩
      apply h
      refine ⟨c * w, ?_⟩
      rw [Units.val_mul, mul_pow]
      linear_combination hw
    rw [kpPowerClassWeight_eq_zero η h', kpPowerClassWeight_eq_zero η h, mul_zero]

/-- On the `n`-th powers of units: `G(yⁿ) = |y|⁻ⁿ η(y)⁻¹`. -/
theorem kpPowerClassWeight_pow (hn0 : n ≠ 0) (hη : ∀ ζ : Fˣ, ζ ^ n = 1 → η ζ = 1) (y : Fˣ) :
    kpPowerClassWeight n η ((y : F) ^ n) =
      ((absF (y : F) : ℂ) ^ n)⁻¹ * (η y : ℂ)⁻¹ := by
  have hpw : (y : F) ^ n * ((y⁻¹ : Fˣ) : F) ^ n = 1 := by
    rw [← mul_pow, Units.val_inv_eq_inv_val, mul_inv_cancel₀ y.ne_zero, one_pow]
  rw [kpPowerClassWeight_eq η hn0 hη hpw, Units.val_inv_eq_inv_val, map_inv₀, map_inv,
    Units.val_inv_eq_inv_val]
  push_cast
  ring

/-- The weight is multiplicative on the inverses of `n`-th powers. -/
theorem kpPowerClassWeight_mul (hn0 : n ≠ 0) (hη : ∀ ζ : Fˣ, ζ ^ n = 1 → η ζ = 1) {p p' : F}
    (hp : ∃ w : Fˣ, p * (w : F) ^ n = 1) (hp' : ∃ w : Fˣ, p' * (w : F) ^ n = 1) :
    kpPowerClassWeight n η (p * p') = kpPowerClassWeight n η p * kpPowerClassWeight n η p' := by
  obtain ⟨w, hw⟩ := hp
  obtain ⟨w', hw'⟩ := hp'
  have hww : p * p' * ((w * w' : Fˣ) : F) ^ n = 1 := by
    rw [Units.val_mul, mul_pow]
    calc p * p' * ((w : F) ^ n * (w' : F) ^ n) = (p * (w : F) ^ n) * (p' * (w' : F) ^ n) := by ring
      _ = 1 := by rw [hw, hw', one_mul]
  rw [kpPowerClassWeight_eq η hn0 hη hww, kpPowerClassWeight_eq η hn0 hη hw,
    kpPowerClassWeight_eq η hn0 hη hw', Units.val_mul, map_mul, map_mul]
  push_cast
  ring

end Weight

section CharacterIntegral

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F] (μF : Measure F) [μF.IsAddHaarMeasure]

local notation "absF" => LocalField.residueNormalizedAbsoluteValue F
local notation "𝒱" => ValuativeRel.valuation F

open Classical in
/-- **Character integrals over subgroups of units.** Let `S ⊆ F` consist of units, be closed under
    products and inverses, and let `ψ` be multiplicative on `S`. Then `∫_S ψ` is the measure of `S`
    if `ψ = 1` on `S`, and `0` otherwise. -/
theorem setIntegral_multiplicative (S : Set F) (hSm : MeasurableSet S) (hS1 : ∀ x ∈ S, 𝒱 x = 1)
    (hSmul : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S) (hSinv : ∀ x ∈ S, x⁻¹ ∈ S) (ψ : F → ℂ)
    (hψ : ∀ x ∈ S, ∀ y ∈ S, ψ (x * y) = ψ x * ψ y) :
    ∫ x in S, ψ x ∂μF = if ∀ x ∈ S, ψ x = 1 then (μF.real S : ℂ) else 0 := by
  classical
  split_ifs with h1
  · rw [setIntegral_congr_fun hSm (g := fun _ => (1 : ℂ)) (fun x hx => h1 x hx),
      setIntegral_const, Complex.real_smul, mul_one]
  · push Not at h1
    obtain ⟨k, hk, hψk⟩ := h1
    have hk0 : k ≠ 0 := by
      intro h
      have := hS1 k hk
      rw [h, map_zero] at this
      exact zero_ne_one this
    have habs : absF k = 1 :=
      LocalField.residueNormalizedAbsoluteValue_unit F (Units.mk0 k hk0)
        ((Valuation.mem_unitGroup_iff _ _ _).mpr (hS1 k hk))
    have hpre : ∀ x, x ∈ S ↔ k * x ∈ S := by
      intro x
      constructor
      · intro hx
        exact hSmul k hk x hx
      · intro hx
        have h' := hSmul _ (hSinv k hk) _ hx
        rwa [← mul_assoc, inv_mul_cancel₀ hk0, one_mul] at h'
    have hI : ∫ x, S.indicator ψ x ∂μF = ψ k * ∫ x, S.indicator ψ x ∂μF := by
      have h := integral_comp_mul_left_residueAbs μF k hk0 (S.indicator ψ)
      rw [habs] at h
      simp only [Complex.ofReal_one, inv_one, one_mul] at h
      conv_lhs => rw [← h]
      rw [← integral_const_mul]
      congr 1
      funext x
      by_cases hx : x ∈ S
      · rw [Set.indicator_of_mem ((hpre x).mp hx), Set.indicator_of_mem hx, hψ k hk x hx]
      · rw [Set.indicator_of_notMem (fun h' => hx ((hpre x).mpr h')),
          Set.indicator_of_notMem hx, mul_zero]
    have h0 : (1 - ψ k) * ∫ x, S.indicator ψ x ∂μF = 0 := by
      rw [sub_mul, one_mul, ← hI, sub_self]
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd (sub_eq_zero.mp h).symm hψk
    · rw [← integral_indicator hSm]
      exact h

end CharacterIntegral

section Regions

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {ϖ : Fˣ} (hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ)

local notation "𝒱" => ValuativeRel.valuation F

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
include hϖ in
/-- For `j ≥ 1`, `v(p - 1) ≤ v(ϖ)^j v(p)` exactly when `p ∈ 1 + ϖ^j 𝒪`. -/
theorem valuation_sub_one_le_mul_iff_of_pos {p : F} (hp : p ≠ 0) {j : ℤ} (hj : 1 ≤ j) :
    𝒱 (p - 1) ≤ 𝒱 (ϖ : F) ^ j * 𝒱 p ↔ 𝒱 (p - 1) ≤ 𝒱 (ϖ : F) ^ j := by
  have hpos : 0 < 𝒱 (ϖ : F) := GeneralLinear.Iwasawa.valuation_pos _ ϖ
  have hlt1 : 𝒱 (ϖ : F) ^ j < 1 := zpow_lt_one₀ hpos hϖ.1 (by omega)
  have hvp : 0 < 𝒱 p := (Valuation.pos_iff _).mpr hp
  constructor
  · intro h
    rcases lt_trichotomy (𝒱 p) 1 with h1 | h1 | h1
    · have e : 𝒱 (p - 1) = 1 := by
        rw [Valuation.map_sub_eq_of_lt_right _ (by rwa [map_one]), map_one]
      rw [e] at h
      exact absurd (h.trans_lt (mul_lt_one_of_lt_of_le hlt1 h1.le)) (lt_irrefl 1)
    · rwa [h1, mul_one] at h
    · have e : 𝒱 (p - 1) = 𝒱 p := Valuation.map_sub_eq_of_lt_left _ (by rwa [map_one])
      rw [e] at h
      have := mul_lt_of_lt_one_left hvp hlt1
      exact absurd (h.trans_lt this) (lt_irrefl _)
  · intro h
    have hunit : 𝒱 p = 1 := by
      have e : p = (p - 1) + 1 := by ring
      rw [e, Valuation.map_add_eq_of_lt_right _ (by rw [map_one]; exact h.trans_lt hlt1), map_one]
    rwa [hunit, mul_one]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
include hϖ in
/-- For `j ≤ 0`, `v(p - 1) ≤ v(ϖ)^j v(p)` exactly when `p ∉ ϖ^{1-j} 𝒪`. -/
theorem valuation_sub_one_le_mul_iff_of_nonpos {p : F} (hp : p ≠ 0) {j : ℤ} (hj : j ≤ 0) :
    𝒱 (p - 1) ≤ 𝒱 (ϖ : F) ^ j * 𝒱 p ↔ p ∉ uniformizerBall ϖ (1 - j) := by
  have hpos : 0 < 𝒱 (ϖ : F) := GeneralLinear.Iwasawa.valuation_pos _ ϖ
  have hone : 1 ≤ 𝒱 (ϖ : F) ^ j := one_le_zpow_of_nonpos₀ hpos hϖ.1.le hj
  set u : Fˣ := Units.mk0 p hp with hu
  have hup : (u : F) = p := rfl
  have hball : p ∈ uniformizerBall ϖ (1 - j) ↔ 1 - j ≤ ord hϖ u := by
    rw [← hup]
    exact units_mem_uniformizerBall_iff hϖ u (1 - j)
  have hv : 𝒱 p = 𝒱 (ϖ : F) ^ ord hϖ u := by rw [← hup]; exact valuation_eq_pow_ord hϖ u
  rw [hball]
  rcases le_or_gt 1 (𝒱 p) with h1 | h1
  · have hle : 𝒱 (p - 1) ≤ 𝒱 p := by
      rcases eq_or_lt_of_le h1 with h1 | h1
      · calc 𝒱 (p - 1) ≤ max (𝒱 p) (𝒱 1) := Valuation.map_sub _ _ _
          _ = 𝒱 p := by rw [map_one, ← h1, max_self]
      · rw [Valuation.map_sub_eq_of_lt_left _ (by rwa [map_one])]
    have hord : ord hϖ u ≤ 0 := by
      rw [hv] at h1
      have := (zpow_le_zpow_iff_right_of_lt_one₀ hpos hϖ.1 (m := 0) (n := ord hϖ u)).mp
        (by rwa [zpow_zero])
      exact this
    constructor
    · intro _
      omega
    · intro _
      calc 𝒱 (p - 1) ≤ 𝒱 p := hle
        _ ≤ 𝒱 (ϖ : F) ^ j * 𝒱 p := le_mul_of_one_le_left zero_le hone
  · have e : 𝒱 (p - 1) = 1 := by
      rw [Valuation.map_sub_eq_of_lt_right _ (by rwa [map_one]), map_one]
    rw [e, hv, ← zpow_add₀ hpos.ne']
    have h0 : (1 : ValuativeRel.ValueGroupWithZero F) = 𝒱 (ϖ : F) ^ (0 : ℤ) := by rw [zpow_zero]
    rw [h0, zpow_le_zpow_iff_right_of_lt_one₀ hpos hϖ.1]
    omega

end Regions

section Integrals

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {ϖ : Fˣ} (hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ) {n : ℕ}
  (η : Fˣ →* ℂˣ)

local notation "𝒱" => ValuativeRel.valuation F
local notation "absF" => LocalField.residueNormalizedAbsoluteValue F

variable (ϖ n) in
/-- The `n`-th powers in the principal units `1 + ϖ^i 𝒪`. -/
def kpPowerUnitSet (i : ℕ) : Set F :=
  {p | 𝒱 (p - 1) ≤ 𝒱 (ϖ : F) ^ i} ∩ powerClassSet n (1 : Fˣ)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem mem_powerClassSet_one_iff (p : F) :
    p ∈ powerClassSet n (1 : Fˣ) ↔ ∃ w : Fˣ, p * (w : F) ^ n = 1 := by
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨w⁻¹, ?_⟩
    rw [one_mul, Units.val_pow_eq_pow_val, ← mul_pow, Units.mul_inv, one_pow]
  · rintro ⟨w, hw⟩
    refine ⟨w⁻¹, ?_⟩
    have hp : p ≠ 0 := left_ne_zero_of_mul_eq_one hw
    rw [one_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, inv_pow]
    rw [eq_comm, ← mul_eq_one_iff_eq_inv₀ (pow_ne_zero _ w.ne_zero)]
    exact hw

include hϖ in
omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The region condition `v((p - 1)/(t p)) ≤ v(ϖ)^M` in terms of `j = M + ord t`. -/
theorem valuation_sub_one_div_le_iff {p : F} (hp : p ≠ 0) (t : Fˣ) (M : ℕ) :
    𝒱 ((p - 1) / ((t : F) * p)) ≤ 𝒱 (ϖ : F) ^ M ↔
      𝒱 (p - 1) ≤ 𝒱 (ϖ : F) ^ ((M : ℤ) + ord hϖ t) * 𝒱 p := by
  have hpos : 0 < 𝒱 (ϖ : F) := GeneralLinear.Iwasawa.valuation_pos _ ϖ
  have htp : 0 < 𝒱 ((t : F) * p) := (Valuation.pos_iff _).mpr (mul_ne_zero t.ne_zero hp)
  rw [map_div₀, div_le_iff₀ htp, map_mul, valuation_eq_pow_ord hϖ t, zpow_add₀ hpos.ne',
    zpow_natCast, mul_assoc]

include hϖ in
/-- Case `M + ord t ≥ 1`: the integrand is the weight on the `n`-th powers in `1 + ϖ^i 𝒪`. -/
theorem kpPowerClassWeight_mul_ite_of_pos (t : Fˣ) (M i : ℕ) (hi : (i : ℤ) = M + ord hϖ t)
    (hi1 : 1 ≤ i) (p : F) :
    kpPowerClassWeight n η p * (if 𝒱 ((p - 1) / ((t : F) * p)) ≤ 𝒱 (ϖ : F) ^ M then 1 else 0) =
      (kpPowerUnitSet ϖ n i).indicator (kpPowerClassWeight n η) p := by
  classical
  by_cases hw : ∃ w : Fˣ, p * (w : F) ^ n = 1
  · have hp : p ≠ 0 := left_ne_zero_of_mul_eq_one hw.choose_spec
    have hcond : 𝒱 ((p - 1) / ((t : F) * p)) ≤ 𝒱 (ϖ : F) ^ M ↔ p ∈ kpPowerUnitSet ϖ n i := by
      rw [valuation_sub_one_div_le_iff hϖ hp t M, ← hi,
        valuation_sub_one_le_mul_iff_of_pos hϖ hp (by omega), zpow_natCast]
      exact ⟨fun h => ⟨h, (mem_powerClassSet_one_iff p).mpr hw⟩, fun h => h.1⟩
    by_cases hc : p ∈ kpPowerUnitSet ϖ n i
    · rw [Set.indicator_of_mem hc, ite_eq_left (hcond.mpr hc), mul_one]
    · rw [Set.indicator_of_notMem hc, ite_eq_right (fun h => hc (hcond.mp h)), mul_zero]
  · rw [kpPowerClassWeight_eq_zero η hw, zero_mul]
    by_cases hc : p ∈ kpPowerUnitSet ϖ n i
    · rw [Set.indicator_of_mem hc, kpPowerClassWeight_eq_zero η hw]
    · rw [Set.indicator_of_notMem hc]

include hϖ in
/-- Case `M + ord t ≤ 0`: the integrand is the weight off the ball `ϖ^{k+1} 𝒪`,
    `k = -(M + ord t)`. -/
theorem kpPowerClassWeight_mul_ite_of_nonpos (t : Fˣ) (M : ℕ) (k : ℤ) (hk : k = -(M + ord hϖ t))
    (hk0 : 0 ≤ k) (p : F) :
    kpPowerClassWeight n η p * (if 𝒱 ((p - 1) / ((t : F) * p)) ≤ 𝒱 (ϖ : F) ^ M then 1 else 0) =
      (uniformizerBall ϖ (k + 1))ᶜ.indicator (kpPowerClassWeight n η) p := by
  classical
  by_cases hw : ∃ w : Fˣ, p * (w : F) ^ n = 1
  · have hp : p ≠ 0 := left_ne_zero_of_mul_eq_one hw.choose_spec
    have hcond : 𝒱 ((p - 1) / ((t : F) * p)) ≤ 𝒱 (ϖ : F) ^ M ↔
        p ∈ (uniformizerBall ϖ (k + 1))ᶜ := by
      rw [valuation_sub_one_div_le_iff hϖ hp t M,
        valuation_sub_one_le_mul_iff_of_nonpos hϖ hp (by omega)]
      rw [Set.mem_compl_iff]
      have e : 1 - ((M : ℤ) + ord hϖ t) = k + 1 := by omega
      rw [e]
    by_cases hc : p ∈ (uniformizerBall ϖ (k + 1))ᶜ
    · rw [Set.indicator_of_mem hc, ite_eq_left (hcond.mpr hc), mul_one]
    · rw [Set.indicator_of_notMem hc, ite_eq_right (fun h => hc (hcond.mp h)), mul_zero]
  · rw [kpPowerClassWeight_eq_zero η hw, zero_mul]
    by_cases hc : p ∈ (uniformizerBall ϖ (k + 1))ᶜ
    · rw [Set.indicator_of_mem hc, kpPowerClassWeight_eq_zero η hw]
    · rw [Set.indicator_of_notMem hc]

end Integrals

section IntegralValues

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {ϖ : Fˣ} (hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ) {n : ℕ}
  (hn : (n : F) ≠ 0) (η : Fˣ →* ℂˣ) (hη : ∀ ζ : Fˣ, ζ ^ n = 1 → η ζ = 1)
  [MeasurableSpace F] [BorelSpace F] (μF : Measure F) [μF.IsAddHaarMeasure]

local notation "𝒱" => ValuativeRel.valuation F
local notation "absF" => LocalField.residueNormalizedAbsoluteValue F

include hϖ hn hη in
open Classical in
/-- Integral of the weight over the `n`-th powers in `1 + ϖ^i 𝒪`, `i ≥ 1`. -/
theorem integral_indicator_kpPowerUnitSet (i : ℕ) (hi : 1 ≤ i) :
    ∫ p, (kpPowerUnitSet ϖ n i).indicator (kpPowerClassWeight n η) p ∂μF =
      if ∀ p ∈ kpPowerUnitSet ϖ n i, kpPowerClassWeight n η p = 1 then
        (μF.real (kpPowerUnitSet ϖ n i) : ℂ) else 0 := by
  have hn0 : n ≠ 0 := fun h => hn (by rw [h, Nat.cast_zero])
  have hpos : 0 < 𝒱 (ϖ : F) := GeneralLinear.Iwasawa.valuation_pos _ ϖ
  have hlt : 𝒱 (ϖ : F) ^ i < 1 := pow_lt_one₀ zero_le hϖ.1 (by omega)
  have hmeas : MeasurableSet (kpPowerUnitSet ϖ n i) := by
    refine MeasurableSet.inter ?_ (isOpen_powerClassSet hn 1).measurableSet
    have h : {p : F | 𝒱 (p - 1) ≤ 𝒱 (ϖ : F) ^ i} =
        (fun p => p - 1) ⁻¹' uniformizerBall ϖ (i : ℤ) := by
      ext p
      simp [uniformizerBall, zpow_natCast]
    rw [h]
    exact measurable_sub_const 1 (measurableSet_uniformizerBall (ϖ := ϖ) (i : ℤ))
  have hunit : ∀ p ∈ kpPowerUnitSet ϖ n i, 𝒱 p = 1 := by
    intro p hp
    have e : p = (p - 1) + 1 := by ring
    rw [e, Valuation.map_add_eq_of_lt_right _ (by rw [map_one]; exact hp.1.trans_lt hlt), map_one]
  rw [integral_indicator hmeas]
  apply setIntegral_multiplicative μF _ hmeas hunit
  · intro x hx y hy
    refine ⟨?_, ?_⟩
    · have e : x * y - 1 = (x - 1) * y + (y - 1) := by ring
      show 𝒱 (x * y - 1) ≤ 𝒱 (ϖ : F) ^ i
      rw [e]
      refine (Valuation.map_add _ _ _).trans (max_le ?_ hy.1)
      rw [map_mul, hunit y hy, mul_one]
      exact hx.1
    · obtain ⟨w, hw⟩ := (mem_powerClassSet_one_iff x).mp hx.2
      obtain ⟨w', hw'⟩ := (mem_powerClassSet_one_iff y).mp hy.2
      refine (mem_powerClassSet_one_iff _).mpr ⟨w * w', ?_⟩
      rw [Units.val_mul, mul_pow]
      calc x * y * ((w : F) ^ n * (w' : F) ^ n) = (x * (w : F) ^ n) * (y * (w' : F) ^ n) := by ring
        _ = 1 := by rw [hw, hw', one_mul]
  · intro x hx
    have hx0 : x ≠ 0 := by
      intro h
      have := hunit x hx
      rw [h, map_zero] at this
      exact zero_ne_one this
    refine ⟨?_, ?_⟩
    · show 𝒱 (x⁻¹ - 1) ≤ 𝒱 (ϖ : F) ^ i
      have e : x⁻¹ - 1 = -(x - 1) * x⁻¹ := by field_simp; ring
      rw [e, map_mul, Valuation.map_neg, map_inv₀, hunit x hx, inv_one, mul_one]
      exact hx.1
    · obtain ⟨w, hw⟩ := (mem_powerClassSet_one_iff x).mp hx.2
      refine (mem_powerClassSet_one_iff _).mpr ⟨w⁻¹, ?_⟩
      rw [Units.val_inv_eq_inv_val, inv_pow, ← mul_inv, hw, inv_one]
  · intro x hx y hy
    exact kpPowerClassWeight_mul η hn0 hη ((mem_powerClassSet_one_iff x).mp hx.2)
      ((mem_powerClassSet_one_iff y).mp hy.2)

include hn hη in
/-- Scaling of the weight on complements of balls: the integral over `ord p ≤ k - n` is `η(ϖ)`
    times the integral over `ord p ≤ k`. -/
theorem integral_compl_uniformizerBall_sub (k : ℤ) :
    ∫ p, (uniformizerBall ϖ (k + 1 - n))ᶜ.indicator (kpPowerClassWeight n η) p ∂μF =
      (η ϖ : ℂ) * ∫ p, (uniformizerBall ϖ (k + 1))ᶜ.indicator (kpPowerClassWeight n η) p ∂μF := by
  classical
  have hn0 : n ≠ 0 := fun h => hn (by rw [h, Nat.cast_zero])
  set φ := (uniformizerBall ϖ (k + 1))ᶜ.indicator (kpPowerClassWeight n η) with hφ
  set φ' := (uniformizerBall ϖ (k + 1 - n))ᶜ.indicator (kpPowerClassWeight n η) with hφ'
  have hc : ((ϖ : F) ^ n) ≠ 0 := pow_ne_zero _ ϖ.ne_zero
  have h := integral_comp_mul_left_residueAbs μF ((ϖ : F) ^ n) hc φ
  have hpt : ∀ p, φ ((ϖ : F) ^ n * p) =
      ((absF (ϖ : F) : ℂ) ^ n)⁻¹ * (η ϖ : ℂ)⁻¹ * φ' p := by
    intro p
    have hmem : (ϖ : F) ^ n * p ∈ uniformizerBall ϖ (k + 1) ↔
        p ∈ uniformizerBall ϖ (k + 1 - n) := by
      have := mul_mem_uniformizerBall_iff (ϖ := ϖ) (n : ℤ) (k + 1) p
      rwa [Units.val_zpow_eq_zpow_val, zpow_natCast] at this
    rw [hφ, hφ', Set.indicator_apply, Set.indicator_apply]
    simp only [Set.mem_compl_iff, hmem]
    split_ifs
    · ring
    · exact kpPowerClassWeight_pow_mul η hn0 hη ϖ p
  simp only [hpt] at h
  rw [integral_const_mul, map_pow] at h
  push_cast at h
  have hA : ((absF (ϖ : F) : ℂ) ^ n) ≠ 0 := pow_ne_zero _ (by
    exact_mod_cast (residueAbs_uniformizer_pos (ϖ := ϖ) (F := F)).ne')
  have hB : (η ϖ : ℂ) ≠ 0 := Units.ne_zero _
  calc ∫ p, φ' p ∂μF = (η ϖ : ℂ) * ((absF (ϖ : F) : ℂ) ^ n *
        (((absF (ϖ : F) : ℂ) ^ n)⁻¹ * (η ϖ : ℂ)⁻¹ * ∫ p, φ' p ∂μF)) := by
        field_simp
    _ = (η ϖ : ℂ) * ∫ p, φ p ∂μF := by
        rw [h]
        field_simp

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] in
/-- The only multiple of `n` in the window `[k + 1 - n, k]` is `n ⌊k/n⌋`. -/
theorem window_mul_iff (hn0 : n ≠ 0) (k m : ℤ) :
    (k + 1 - n ≤ n * (k / n + m) ∧ n * (k / n + m) < k + 1) ↔ m = 0 := by
  have hnpos : (0 : ℤ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hdiv := Int.mul_ediv_add_emod k n
  have hr0 := Int.emod_nonneg k hnpos.ne'
  have hr1 := Int.emod_lt_of_pos k hnpos
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : n * m < n * 1 := by nlinarith
    have h4 : n * (-1) < n * m := by nlinarith
    have h5 := lt_of_mul_lt_mul_left h3 hnpos.le
    have h6 := lt_of_mul_lt_mul_left h4 hnpos.le
    omega
  · rintro rfl
    constructor <;> nlinarith

include hϖ hn hη in
/-- The weight over the shell `ord p ∈ [k + 1 - n, k]` is `η(ϖ)^{-⌊k/n⌋}` times its integral over
    the `n`-th powers of units. -/
theorem integral_residueShell_kpPowerClassWeight (k : ℤ) :
    ∫ p, (residueShell ϖ n (k + 1 - n)).indicator (kpPowerClassWeight n η) p ∂μF =
      ((η ϖ ^ (-(k / (n : ℤ))) : ℂˣ) : ℂ) *
        ∫ p, (unitPowerSet F n).indicator (kpPowerClassWeight n η) p ∂μF := by
  classical
  have hn0 : n ≠ 0 := fun h => hn (by rw [h, Nat.cast_zero])
  set l := k / (n : ℤ) with hl
  set c : Fˣ := ϖ ^ l with hc
  set ψ := (residueShell ϖ n (k + 1 - n)).indicator (kpPowerClassWeight n η) with hψ
  have hc0 : ((c : F) ^ n) ≠ 0 := pow_ne_zero _ c.ne_zero
  have h := integral_comp_mul_left_residueAbs μF ((c : F) ^ n) hc0 ψ
  have hpt : ∀ p, ψ ((c : F) ^ n * p) = ((absF (c : F) : ℂ) ^ n)⁻¹ * (η c : ℂ)⁻¹ *
      (unitPowerSet F n).indicator (kpPowerClassWeight n η) p := by
    intro p
    by_cases hw : ∃ w : Fˣ, p * (w : F) ^ n = 1
    · obtain ⟨w, hw⟩ := hw
      set v : Fˣ := w⁻¹ with hv
      have hp : p = ((v ^ n : Fˣ) : F) := by
        rw [Units.val_pow_eq_pow_val, hv, Units.val_inv_eq_inv_val, inv_pow]
        exact eq_inv_of_mul_eq_one_left hw
      have hcp : (c : F) ^ n * p = (((c * v) ^ n : Fˣ) : F) := by
        rw [hp, ← Units.val_pow_eq_pow_val, ← Units.val_mul, mul_pow]
      have hshell : (c : F) ^ n * p ∈ residueShell ϖ n (k + 1 - n) ↔ ord hϖ v = 0 := by
        rw [hcp, units_mem_residueShell_iff hϖ, ← zpow_natCast, ord_zpow, ord_mul, hc, ord_zpow,
          ord_uniformizer, mul_one]
        have := window_mul_iff (n := n) hn0 k (ord hϖ v)
        rw [← hl] at this
        constructor
        · rintro ⟨h1, h2⟩
          exact this.mp ⟨by linarith, by linarith⟩
        · intro h0
          obtain ⟨h1, h2⟩ := this.mpr h0
          exact ⟨by linarith, by linarith⟩
      have hunit : p ∈ unitPowerSet F n ↔ ord hϖ v = 0 := by
        constructor
        · rintro ⟨h1, -⟩
          rw [hp] at h1
          have h2 := (ord_eq_zero_iff hϖ (v ^ n)).mpr h1
          rw [← zpow_natCast, ord_zpow] at h2
          rcases mul_eq_zero.mp h2 with h3 | h3
          · exact absurd (by exact_mod_cast h3) hn0
          · exact h3
        · intro h0
          refine ⟨?_, (mem_powerClassSet_one_iff p).mpr ⟨w, hw⟩⟩
          rw [hp]
          apply (ord_eq_zero_iff hϖ (v ^ n)).mp
          rw [← zpow_natCast, ord_zpow, h0, mul_zero]
      have hG : kpPowerClassWeight n η ((c : F) ^ n * p) =
          ((absF (c : F) : ℂ) ^ n)⁻¹ * (η c : ℂ)⁻¹ * kpPowerClassWeight n η p :=
        kpPowerClassWeight_pow_mul η hn0 hη c p
      simp only [hψ, Set.indicator_apply, hshell, hunit, hG]
      split_ifs <;> ring
    · have hw' : ¬ ∃ w : Fˣ, (c : F) ^ n * p * (w : F) ^ n = 1 := by
        rintro ⟨w, hw'⟩
        apply hw
        refine ⟨c * w, ?_⟩
        rw [Units.val_mul, mul_pow]
        linear_combination hw'
      simp only [hψ, Set.indicator_apply, kpPowerClassWeight_eq_zero η hw',
        kpPowerClassWeight_eq_zero η hw]
      split_ifs <;> ring
  simp only [hpt] at h
  rw [integral_const_mul, map_pow] at h
  push_cast at h
  have hA : ((absF (c : F) : ℂ) ^ n) ≠ 0 := pow_ne_zero _ (by
    exact_mod_cast ((LocalField.residueNormalizedAbsoluteValue F).pos c.ne_zero).ne')
  have hB : (η c : ℂ) ≠ 0 := Units.ne_zero _
  have hηc : ((η ϖ ^ (-l) : ℂˣ) : ℂ) = (η c : ℂ)⁻¹ := by
    rw [hc, map_zpow, zpow_neg, Units.val_inv_eq_inv_val]
  rw [hηc]
  calc ∫ p, ψ p ∂μF = (absF (c : F) : ℂ) ^ n * (((absF (c : F) : ℂ) ^ n)⁻¹ * ∫ p, ψ p ∂μF) := by
        field_simp
    _ = _ := by
        rw [← h]
        field_simp

include hϖ hn hη in
/-- The tail identity `(1 - η(ϖ)) ∫_{ord p ≤ k} G = η(ϖ)^{-⌊k/n⌋} ∫_{𝒪^{×n}} G`. -/
theorem sub_mul_integral_compl_uniformizerBall (k : ℤ)
    (hint : Integrable ((uniformizerBall ϖ (k + 1))ᶜ.indicator (kpPowerClassWeight n η)) μF) :
    (1 - (η ϖ : ℂ)) * ∫ p, (uniformizerBall ϖ (k + 1))ᶜ.indicator (kpPowerClassWeight n η) p ∂μF =
      ((η ϖ ^ (-(k / (n : ℤ))) : ℂˣ) : ℂ) *
        ∫ p, (unitPowerSet F n).indicator (kpPowerClassWeight n η) p ∂μF := by
  classical
  set φ := (uniformizerBall ϖ (k + 1))ᶜ.indicator (kpPowerClassWeight n η) with hφ
  have hsub : uniformizerBall ϖ (k + 1) ⊆ uniformizerBall ϖ (k + 1 - n) :=
    uniformizerBall_anti hϖ (by omega)
  have hshell : residueShell ϖ n (k + 1 - n) =
      uniformizerBall ϖ (k + 1 - n) \ uniformizerBall ϖ (k + 1) := by
    rw [residueShell, sub_add_cancel]
  have hsplit : φ = (uniformizerBall ϖ (k + 1 - n))ᶜ.indicator φ +
      (residueShell ϖ n (k + 1 - n)).indicator φ := by
    funext p
    rw [hshell, Pi.add_apply]
    by_cases h1 : p ∈ uniformizerBall ϖ (k + 1 - n) <;>
      by_cases h2 : p ∈ uniformizerBall ϖ (k + 1) <;>
      simp [hφ, h1, h2]
  have hφ1 : (uniformizerBall ϖ (k + 1 - n))ᶜ.indicator φ =
      (uniformizerBall ϖ (k + 1 - n))ᶜ.indicator (kpPowerClassWeight n η) := by
    funext p
    by_cases h1 : p ∈ uniformizerBall ϖ (k + 1 - n) <;>
      by_cases h2 : p ∈ uniformizerBall ϖ (k + 1) <;>
      simp [hφ, h1, h2]
    exact absurd (hsub h2) h1
  have hφ2 : (residueShell ϖ n (k + 1 - n)).indicator φ =
      (residueShell ϖ n (k + 1 - n)).indicator (kpPowerClassWeight n η) := by
    funext p
    rw [hshell]
    by_cases h1 : p ∈ uniformizerBall ϖ (k + 1 - n) <;>
      by_cases h2 : p ∈ uniformizerBall ϖ (k + 1) <;>
      simp [hφ, h1, h2]
  have hm1 : MeasurableSet (uniformizerBall ϖ (k + 1 - n))ᶜ :=
    (measurableSet_uniformizerBall (ϖ := ϖ) _).compl
  have hm2 : MeasurableSet (residueShell ϖ n (k + 1 - n)) := measurableSet_residueShell _ _
  have hI : ∫ p, φ p ∂μF = (η ϖ : ℂ) * ∫ p, φ p ∂μF +
      ((η ϖ ^ (-(k / (n : ℤ))) : ℂˣ) : ℂ) *
        ∫ p, (unitPowerSet F n).indicator (kpPowerClassWeight n η) p ∂μF := by
    conv_lhs => rw [hsplit]
    rw [integral_add' (hint.indicator hm1) (hint.indicator hm2), hφ1, hφ2,
      integral_compl_uniformizerBall_sub hn η hη μF k,
      integral_residueShell_kpPowerClassWeight hϖ hn η hη μF k]
  rw [sub_mul, one_mul]
  linear_combination hI

include hϖ hn hη in
open Classical in
/-- The integral of the weight over `𝒪^{×n}`: its measure if `η` is trivial on units, `0`
    otherwise. -/
theorem integral_indicator_unitPowerSet :
    ∫ p, (unitPowerSet F n).indicator (kpPowerClassWeight n η) p ∂μF =
      if ∀ a : Fˣ, 𝒱 (a : F) = 1 → η a = 1 then (μF.real (unitPowerSet F n) : ℂ) else 0 := by
  have hn0 : n ≠ 0 := fun h => hn (by rw [h, Nat.cast_zero])
  have hmeas : MeasurableSet (unitPowerSet F n) := measurableSet_unitPowerSet hn
  rw [integral_indicator hmeas]
  have hunit : ∀ p ∈ unitPowerSet F n, 𝒱 p = 1 := fun p hp => hp.1
  rw [setIntegral_multiplicative μF _ hmeas hunit]
  · have hiff : (∀ p ∈ unitPowerSet F n, kpPowerClassWeight n η p = 1) ↔
        ∀ a : Fˣ, 𝒱 (a : F) = 1 → η a = 1 := by
      constructor
      · intro h a ha
        have hp : (a : F) ^ n ∈ unitPowerSet F n := by
          refine ⟨show 𝒱 ((a : F) ^ n) = 1 by rw [map_pow, ha, one_pow],
            (mem_powerClassSet_one_iff _).mpr ⟨a⁻¹, ?_⟩⟩
          rw [Units.val_inv_eq_inv_val, ← mul_pow, mul_inv_cancel₀ a.ne_zero, one_pow]
        have h1 := h _ hp
        rw [kpPowerClassWeight_pow η hn0 hη a] at h1
        have habs : absF (a : F) = 1 := LocalField.residueNormalizedAbsoluteValue_unit F a
          ((Valuation.mem_unitGroup_iff _ _ a).mpr ha)
        rw [habs] at h1
        simp only [Complex.ofReal_one, one_pow, inv_one, one_mul, inv_eq_one] at h1
        exact Units.ext h1
      · intro h p hp
        obtain ⟨w, hw⟩ := (mem_powerClassSet_one_iff p).mp hp.2
        have hw1 : 𝒱 (w : F) = 1 := by
          have hp1 : 𝒱 p = 1 := hp.1
          have h1 : 𝒱 (((w ^ n : Fˣ)) : F) = 1 := by
            have h2 := congrArg 𝒱 hw
            rw [map_mul, hp1, one_mul, map_one] at h2
            rwa [Units.val_pow_eq_pow_val]
          have h3 := (ord_eq_zero_iff hϖ _).mpr h1
          rw [← zpow_natCast, ord_zpow] at h3
          have h4 : ord hϖ w = 0 := by
            rcases mul_eq_zero.mp h3 with h | h
            · exact absurd (by exact_mod_cast h) hn0
            · exact h
          exact (ord_eq_zero_iff hϖ w).mp h4
        rw [kpPowerClassWeight_eq η hn0 hη hw, LocalField.residueNormalizedAbsoluteValue_unit F w
          ((Valuation.mem_unitGroup_iff _ _ w).mpr hw1), h w hw1]
        simp
    simp only [hiff]
  · intro x hx y hy
    have hx1 : 𝒱 x = 1 := hx.1
    have hy1 : 𝒱 y = 1 := hy.1
    refine ⟨show 𝒱 (x * y) = 1 by rw [map_mul, hx1, hy1, one_mul], ?_⟩
    obtain ⟨w, hw⟩ := (mem_powerClassSet_one_iff x).mp hx.2
    obtain ⟨w', hw'⟩ := (mem_powerClassSet_one_iff y).mp hy.2
    refine (mem_powerClassSet_one_iff _).mpr ⟨w * w', ?_⟩
    rw [Units.val_mul, mul_pow]
    calc x * y * ((w : F) ^ n * (w' : F) ^ n) = (x * (w : F) ^ n) * (y * (w' : F) ^ n) := by ring
      _ = 1 := by rw [hw, hw', one_mul]
  · intro x hx
    have hx1 : 𝒱 x = 1 := hx.1
    refine ⟨show 𝒱 x⁻¹ = 1 by rw [map_inv₀, hx1, inv_one], ?_⟩
    obtain ⟨w, hw⟩ := (mem_powerClassSet_one_iff x).mp hx.2
    refine (mem_powerClassSet_one_iff _).mpr ⟨w⁻¹, ?_⟩
    rw [Units.val_inv_eq_inv_val, inv_pow, ← mul_inv, hw, inv_one]
  · intro x hx y hy
    exact kpPowerClassWeight_mul η hn0 hη ((mem_powerClassSet_one_iff x).mp hx.2)
      ((mem_powerClassSet_one_iff y).mp hy.2)

end IntegralValues

section InnerValue

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {ϖ : Fˣ} (hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ) {n : ℕ}
  [MeasurableSpace F] [BorelSpace F] (μF : Measure F) [μF.IsAddHaarMeasure]

local notation "𝒱" => ValuativeRel.valuation F
local notation "absF" => LocalField.residueNormalizedAbsoluteValue F

variable (ϖ n) in
open Classical in
/-- The explicit averaged inner value at order `j` of the outer parameter: `E ∫_{K_i} G_χ` if
    `i = M + j ≥ 1`, and `T^{-⌊-(M+j)/n⌋} μ(𝒪^{×n})` for `χ` unramified (`0` otherwise) if
    `M + j ≤ 0`. -/
def kpRankOneInnerValue (χ : Fˣ →* ℂˣ) (E : ℂ) (T : ℂˣ) (M : ℕ) (j : ℤ) : ℂ :=
  if 1 ≤ (M : ℤ) + j then
    E * ∫ p, (kpPowerUnitSet ϖ n ((M : ℤ) + j).toNat).indicator (kpPowerClassWeight n χ) p ∂μF
  else if ∀ a : Fˣ, 𝒱 (a : F) = 1 → χ a = 1 then
    ((T ^ (-((-((M : ℤ) + j)) / (n : ℤ))) : ℂˣ) : ℂ) * (μF.real (unitPowerSet F n) : ℂ)
  else 0

omit [MeasurableSpace F] [BorelSpace F] in
/-- Two characters agreeing on units have the same weight at units. -/
theorem kpPowerClassWeight_congr_unit (hn0 : n ≠ 0) {η χ : Fˣ →* ℂˣ}
    (hηχ : ∀ a : Fˣ, 𝒱 (a : F) = 1 → η a = χ a) {p : F} (hp : 𝒱 p = 1) :
    kpPowerClassWeight n η p = kpPowerClassWeight n χ p := by
  classical
  by_cases hw : ∃ w : Fˣ, p * (w : F) ^ n = 1
  · obtain ⟨w, hw⟩ := hw
    have hw1 : 𝒱 (w : F) = 1 := by
      have h1 := congrArg 𝒱 hw
      rw [map_mul, hp, one_mul, map_pow, map_one] at h1
      exact (pow_eq_one_iff.mp h1).resolve_right hn0
    unfold kpPowerClassWeight
    rw [dite_eq_left ⟨w, hw⟩, dite_eq_left ⟨w, hw⟩]
    set w' := (⟨w, hw⟩ : ∃ w : Fˣ, p * (w : F) ^ n = 1).choose with hw'
    have hw'1 : 𝒱 (w' : F) = 1 := by
      have h1 := congrArg 𝒱 (⟨w, hw⟩ : ∃ w : Fˣ, p * (w : F) ^ n = 1).choose_spec
      rw [map_mul, hp, one_mul, map_pow, map_one] at h1
      exact (pow_eq_one_iff.mp h1).resolve_right hn0
    rw [hηχ w' hw'1]
  · rw [kpPowerClassWeight_eq_zero η hw, kpPowerClassWeight_eq_zero χ hw]

include hϖ in
/-- **The averaged inner value in the convergence chamber.** For `‖η(ϖ)‖ < 1`, with `η = χ` on
    units, `E = kpInverseTateFactor ϖ η` times the `p`-integral is `kpRankOneInnerValue`. -/
theorem kpInverseTateFactor_mul_integral_eq_innerValue (hn : (n : F) ≠ 0) (η χ : Fˣ →* ℂˣ)
    (hη : ∀ ζ : Fˣ, ζ ^ n = 1 → η ζ = 1) (hηχ : ∀ a : Fˣ, 𝒱 (a : F) = 1 → η a = χ a)
    (hlt : ‖(η ϖ : ℂ)‖ < 1) (t : Fˣ) (M : ℕ)
    (hint : Integrable (fun p => kpPowerClassWeight n η p *
      (if 𝒱 ((p - 1) / ((t : F) * p)) ≤ 𝒱 (ϖ : F) ^ M then 1 else 0)) μF) :
    kpInverseTateFactor ϖ η * ∫ p, kpPowerClassWeight n η p *
        (if 𝒱 ((p - 1) / ((t : F) * p)) ≤ 𝒱 (ϖ : F) ^ M then 1 else 0) ∂μF =
      kpRankOneInnerValue ϖ n μF χ (kpInverseTateFactor ϖ η) (η ϖ) M (ord hϖ t) := by
  classical
  have hn0 : n ≠ 0 := fun h => hn (by rw [h, Nat.cast_zero])
  unfold kpRankOneInnerValue
  split_ifs with h1 h2
  · -- the region is the `n`-th powers in `1 + ϖ^i 𝒪`
    congr 1
    have hi : (((M : ℤ) + ord hϖ t).toNat : ℤ) = M + ord hϖ t := Int.toNat_of_nonneg (by omega)
    have hreg := fun p => kpPowerClassWeight_mul_ite_of_pos (n := n) hϖ η t M _ hi (by omega) p
    simp only [hreg]
    congr 1
    funext p
    by_cases hp : p ∈ kpPowerUnitSet ϖ n ((M : ℤ) + ord hϖ t).toNat
    · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp]
      have hp1 : 𝒱 p = 1 := by
        have hlt' : 𝒱 (ϖ : F) ^ ((M : ℤ) + ord hϖ t).toNat < 1 :=
          pow_lt_one₀ zero_le hϖ.1 (by omega)
        have e : p = (p - 1) + 1 := by ring
        rw [e, Valuation.map_add_eq_of_lt_right _ (by rw [map_one]; exact hp.1.trans_lt hlt'),
          map_one]
      exact kpPowerClassWeight_congr_unit hn0 hηχ hp1
    · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp]
  · -- the tail, `χ` unramified
    have hk0 : 0 ≤ -((M : ℤ) + ord hϖ t) := by omega
    have hreg := fun p => kpPowerClassWeight_mul_ite_of_nonpos (n := n) hϖ η t M _ rfl hk0 p
    simp only [hreg] at hint ⊢
    have hunr : ∀ a ∈ FML.unitGroup F, η a = 1 := by
      intro a ha
      rw [hηχ a ((Valuation.mem_unitGroup_iff _ _ a).mp ha)]
      exact h2 a ((Valuation.mem_unitGroup_iff _ _ a).mp ha)
    rw [kpInverseTateFactor, ite_eq_left hunr,
      sub_mul_integral_compl_uniformizerBall hϖ hn η hη μF _ hint,
      integral_indicator_unitPowerSet hϖ hn η hη μF]
    have hcond : ∀ a : Fˣ, 𝒱 (a : F) = 1 → η a = 1 := fun a ha => by
      rw [hηχ a ha]; exact h2 a ha
    rw [ite_eq_left hcond]
  · -- the tail, `χ` ramified: the integral vanishes
    have hk0 : 0 ≤ -((M : ℤ) + ord hϖ t) := by omega
    have hreg := fun p => kpPowerClassWeight_mul_ite_of_nonpos (n := n) hϖ η t M _ rfl hk0 p
    simp only [hreg] at hint ⊢
    have hram : ¬ ∀ a ∈ FML.unitGroup F, η a = 1 := by
      intro h
      apply h2
      intro a ha
      rw [← hηχ a ha]
      exact h a ((Valuation.mem_unitGroup_iff _ _ a).mpr ha)
    have hcond : ¬ ∀ a : Fˣ, 𝒱 (a : F) = 1 → η a = 1 := fun h =>
      hram fun a ha => h a ((Valuation.mem_unitGroup_iff _ _ a).mp ha)
    have h0 := sub_mul_integral_compl_uniformizerBall hϖ hn η hη μF _ hint
    rw [integral_indicator_unitPowerSet hϖ hn η hη μF, ite_eq_right hcond, mul_zero] at h0
    have hne : (1 - (η ϖ : ℂ)) ≠ 0 := by
      intro h
      have : (η ϖ : ℂ) = 1 := (sub_eq_zero.mp h).symm
      rw [this, norm_one] at hlt
      exact lt_irrefl _ hlt
    rw [kpInverseTateFactor, ite_eq_right hram, one_mul]
    exact (mul_eq_zero.mp h0).resolve_left hne

variable (ϖ n) in
open Classical in
/-- The outer integrand `|t|⁻¹ · (inner value at ord t)`, extended by `0` at `t = 0`. -/
def kpRankOneOuterIntegrand (χ : Fˣ →* ℂˣ) (E : ℂ) (T : ℂˣ) (M : ℕ) (t : F) : ℂ :=
  if h : t = 0 then 0 else
    ((absF t : ℝ) : ℂ)⁻¹ * kpRankOneInnerValue ϖ n μF χ E T M (ord hϖ (Units.mk0 t h))

end InnerValue

section OuterValue

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {ϖ : Fˣ} (hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ) {n : ℕ}
  [MeasurableSpace F] [BorelSpace F] (μF : Measure F) [μF.IsAddHaarMeasure]
  (χ : Fˣ →* ℂˣ) (E : ℂ) (T : ℂˣ) (M : ℕ)

local notation "𝒱" => ValuativeRel.valuation F
local notation "absF" => LocalField.residueNormalizedAbsoluteValue F

omit [BorelSpace F] [μF.IsAddHaarMeasure] in
/-- The outer integrand away from `0`. -/
theorem kpRankOneOuterIntegrand_of_ne_zero {t : F} (ht : t ≠ 0) :
    kpRankOneOuterIntegrand ϖ hϖ n μF χ E T M t =
      ((absF t : ℝ) : ℂ)⁻¹ * kpRankOneInnerValue ϖ n μF χ E T M (ord hϖ (Units.mk0 t ht)) := by
  unfold kpRankOneOuterIntegrand
  rw [dite_eq_right ht]

omit [BorelSpace F] [μF.IsAddHaarMeasure] in
/-- On a shell `ord t = j`, the outer integrand is `|t|⁻¹` times the inner value at `j`. -/
theorem kpRankOneOuterIntegrand_eq_of_mem_residueShell {j : ℤ} {m : ℕ} {t : F}
    (ht : t ∈ residueShell ϖ m j)
    (hV : ∀ k : ℤ, j ≤ k → k < j + m →
      kpRankOneInnerValue ϖ n μF χ E T M k = kpRankOneInnerValue ϖ n μF χ E T M j) :
    kpRankOneOuterIntegrand ϖ hϖ n μF χ E T M t =
      ((absF t : ℝ) : ℂ)⁻¹ * kpRankOneInnerValue ϖ n μF χ E T M j := by
  have ht0 : t ≠ 0 := ne_zero_of_mem_residueShell ht
  rw [kpRankOneOuterIntegrand_of_ne_zero hϖ μF χ E T M ht0]
  have hu := (units_mem_residueShell_iff hϖ m j (Units.mk0 t ht0)).mp ht
  rw [hV _ hu.1 hu.2]

/-- The outer integral over one shell `ord t = j`. -/
theorem setIntegral_residueShell_kpRankOneOuterIntegrand (j : ℤ) (m : ℕ)
    (hV : ∀ k : ℤ, j ≤ k → k < j + m →
      kpRankOneInnerValue ϖ n μF χ E T M k = kpRankOneInnerValue ϖ n μF χ E T M j) :
    ∫ t in residueShell ϖ m j, kpRankOneOuterIntegrand ϖ hϖ n μF χ E T M t ∂μF =
      ((m * ((1 - absF (ϖ : F)) * μF.real (uniformizerBall ϖ 0)) : ℝ) : ℂ) *
        kpRankOneInnerValue ϖ n μF χ E T M j := by
  rw [setIntegral_congr_fun (measurableSet_residueShell m j)
    (fun t ht => kpRankOneOuterIntegrand_eq_of_mem_residueShell hϖ μF χ E T M ht hV),
    integral_mul_const, (integral_inv_residueAbs_residueShell hϖ μF j m).2]

omit [BorelSpace F] [μF.IsAddHaarMeasure] in
/-- In the tail, shifting the order by `n` multiplies the inner value by `T`. -/
theorem kpRankOneInnerValue_add_of_le (hn0 : n ≠ 0) {j : ℤ} (hj : (M : ℤ) + j + n ≤ 0) :
    kpRankOneInnerValue ϖ n μF χ E T M (j + n) = (T : ℂ) * kpRankOneInnerValue ϖ n μF χ E T M j := by
  classical
  unfold kpRankOneInnerValue
  have h1 : ¬ (1 ≤ (M : ℤ) + (j + n)) := by omega
  have h2 : ¬ (1 ≤ (M : ℤ) + j) := by omega
  rw [ite_eq_right h1, ite_eq_right h2]
  split_ifs
  · have hnz : (n : ℤ) ≠ 0 := by exact_mod_cast hn0
    have e : -((M : ℤ) + (j + n)) = -((M : ℤ) + j) + (-1) * n := by ring
    rw [e, Int.add_mul_ediv_right _ _ hnz, neg_add, neg_neg, zpow_add, zpow_one, Units.val_mul]
    ring
  · ring

omit [BorelSpace F] [μF.IsAddHaarMeasure] in
/-- In the window `M + j ∈ [1 - n, 0]` the inner value is `μ(𝒪^{×n})` (or `0`). -/
theorem kpRankOneInnerValue_of_window {j : ℤ} (hj0 : (M : ℤ) + j ≤ 0) (hj1 : 1 - (n : ℤ) ≤ M + j) :
    kpRankOneInnerValue ϖ n μF χ E T M j =
      kpRankOneInnerValue ϖ n μF χ E T M (-(M : ℤ)) := by
  classical
  unfold kpRankOneInnerValue
  have h1 : ¬ (1 ≤ (M : ℤ) + j) := by omega
  have h1' : ¬ (1 ≤ (M : ℤ) + -(M : ℤ)) := by omega
  rw [ite_eq_right h1, ite_eq_right h1']
  have e1 : -((M : ℤ) + j) / (n : ℤ) = 0 := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; simp
    · exact Int.ediv_eq_zero_of_lt (by omega) (by omega)
  have e2 : -((M : ℤ) + -(M : ℤ)) / (n : ℤ) = 0 := by simp
  rw [e1, e2]

include hϖ in
/-- Scaling of the tail of the outer integral: `∫_{ord t ≤ -M-n} Φ = T⁻¹ ∫_{ord t ≤ -M} Φ`. -/
theorem integral_compl_uniformizerBall_outer (hn0 : n ≠ 0) :
    ∫ t, (uniformizerBall ϖ (1 - M - n))ᶜ.indicator
        (kpRankOneOuterIntegrand ϖ hϖ n μF χ E T M) t ∂μF =
      (T⁻¹ : ℂˣ) * ∫ t, (uniformizerBall ϖ (1 - M))ᶜ.indicator
        (kpRankOneOuterIntegrand ϖ hϖ n μF χ E T M) t ∂μF := by
  classical
  set φ := (uniformizerBall ϖ (1 - M))ᶜ.indicator (kpRankOneOuterIntegrand ϖ hϖ n μF χ E T M)
    with hφ
  set φ' := (uniformizerBall ϖ (1 - M - n))ᶜ.indicator (kpRankOneOuterIntegrand ϖ hϖ n μF χ E T M)
    with hφ'
  have hc : ((ϖ : F) ^ n) ≠ 0 := pow_ne_zero _ ϖ.ne_zero
  have h := integral_comp_mul_left_residueAbs μF ((ϖ : F) ^ n) hc φ
  have hapos : 0 < absF (ϖ : F) := (LocalField.residueNormalizedAbsoluteValue F).pos ϖ.ne_zero
  have hpt : ∀ t, φ ((ϖ : F) ^ n * t) = ((absF (ϖ : F) : ℂ) ^ n)⁻¹ * (T : ℂ) * φ' t := by
    intro t
    have hmem : (ϖ : F) ^ n * t ∈ uniformizerBall ϖ (1 - M) ↔
        t ∈ uniformizerBall ϖ (1 - M - n) := by
      have := mul_mem_uniformizerBall_iff (ϖ := ϖ) (n : ℤ) (1 - M) t
      rwa [Units.val_zpow_eq_zpow_val, zpow_natCast] at this
    rw [hφ, hφ', Set.indicator_apply, Set.indicator_apply]
    simp only [Set.mem_compl_iff, hmem]
    split_ifs with hin
    · ring
    · have ht : t ≠ 0 := fun h0 => hin (h0 ▸ zero_mem_uniformizerBall (ϖ := ϖ) _)
      have hct : (ϖ : F) ^ n * t ≠ 0 := mul_ne_zero hc ht
      rw [kpRankOneOuterIntegrand_of_ne_zero hϖ μF χ E T M hct,
        kpRankOneOuterIntegrand_of_ne_zero hϖ μF χ E T M ht]
      have hord : ord hϖ (Units.mk0 ((ϖ : F) ^ n * t) hct) = ord hϖ (Units.mk0 t ht) + n := by
        have e : Units.mk0 ((ϖ : F) ^ n * t) hct = ϖ ^ n * Units.mk0 t ht := by
          ext
          simp
        rw [e, Conductor.UnramifiedPrincipalSeries.ord_mul, ← zpow_natCast,
          Conductor.UnramifiedPrincipalSeries.ord_zpow,
          Conductor.UnramifiedPrincipalSeries.ord_uniformizer, mul_one, add_comm]
      have htail : (M : ℤ) + ord hϖ (Units.mk0 t ht) + n ≤ 0 := by
        have := (units_mem_uniformizerBall_iff hϖ (Units.mk0 t ht) (1 - M - n)).not.mp hin
        push Not at this
        omega
      rw [hord, kpRankOneInnerValue_add_of_le μF χ E T M hn0 htail, map_mul, map_pow]
      push_cast
      field_simp
  simp only [hpt] at h
  rw [integral_const_mul, map_pow] at h
  push_cast at h
  have hA : ((absF (ϖ : F) : ℂ) ^ n) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hapos.ne')
  have hT : (T : ℂ) ≠ 0 := Units.ne_zero _
  rw [Units.val_inv_eq_inv_val]
  calc ∫ t, φ' t ∂μF = (T : ℂ)⁻¹ * ((absF (ϖ : F) : ℂ) ^ n *
        (((absF (ϖ : F) : ℂ) ^ n)⁻¹ * (T : ℂ) * ∫ t, φ' t ∂μF)) := by
        field_simp
    _ = (T : ℂ)⁻¹ * ∫ t, φ t ∂μF := by
        rw [h]
        field_simp

include hϖ in
/-- The tail of the outer integral: `(1 - T⁻¹) ∫_{ord t ≤ -M} Φ = n (1 - |ϖ|) μ(𝒪) V(-M)`. -/
theorem sub_inv_mul_integral_compl_outer (hn0 : n ≠ 0)
    (hint : Integrable (kpRankOneOuterIntegrand ϖ hϖ n μF χ E T M) μF) :
    (1 - ((T⁻¹ : ℂˣ) : ℂ)) * ∫ t, (uniformizerBall ϖ (1 - M))ᶜ.indicator
        (kpRankOneOuterIntegrand ϖ hϖ n μF χ E T M) t ∂μF =
      ((n * ((1 - absF (ϖ : F)) * μF.real (uniformizerBall ϖ 0)) : ℝ) : ℂ) *
        kpRankOneInnerValue ϖ n μF χ E T M (-(M : ℤ)) := by
  classical
  set Φ := kpRankOneOuterIntegrand ϖ hϖ n μF χ E T M with hΦ
  have hsub : uniformizerBall ϖ (1 - M) ⊆ uniformizerBall ϖ (1 - M - n) :=
    uniformizerBall_anti hϖ (by omega)
  have hshell : residueShell ϖ n (1 - M - n) =
      uniformizerBall ϖ (1 - M - n) \ uniformizerBall ϖ (1 - M) := by
    rw [residueShell, sub_add_cancel]
  have hsplit : (uniformizerBall ϖ (1 - M))ᶜ.indicator Φ =
      (uniformizerBall ϖ (1 - M - n))ᶜ.indicator Φ + (residueShell ϖ n (1 - M - n)).indicator Φ := by
    funext p
    rw [hshell, Pi.add_apply]
    by_cases h1 : p ∈ uniformizerBall ϖ (1 - M - n) <;>
      by_cases h2 : p ∈ uniformizerBall ϖ (1 - M) <;>
      simp [h1, h2]
    exact absurd (hsub h2) h1
  have hm1 : MeasurableSet (uniformizerBall ϖ (1 - M - n))ᶜ :=
    (measurableSet_uniformizerBall (ϖ := ϖ) _).compl
  have hm2 : MeasurableSet (residueShell ϖ n (1 - M - n)) := measurableSet_residueShell _ _
  have hSh : ∫ t, (residueShell ϖ n (1 - M - n)).indicator Φ t ∂μF =
      ((n * ((1 - absF (ϖ : F)) * μF.real (uniformizerBall ϖ 0)) : ℝ) : ℂ) *
        kpRankOneInnerValue ϖ n μF χ E T M (-(M : ℤ)) := by
    rw [integral_indicator hm2, setIntegral_residueShell_kpRankOneOuterIntegrand hϖ μF χ E T M _ n
      (fun k hk1 hk2 => by
        rw [kpRankOneInnerValue_of_window μF χ E T M (by omega) (by omega),
          kpRankOneInnerValue_of_window μF χ E T M (j := 1 - M - n) (by omega) (by omega)]),
      kpRankOneInnerValue_of_window μF χ E T M (j := 1 - M - n) (by omega) (by omega)]
  have hI : ∫ t, (uniformizerBall ϖ (1 - M))ᶜ.indicator Φ t ∂μF =
      ((T⁻¹ : ℂˣ) : ℂ) * ∫ t, (uniformizerBall ϖ (1 - M))ᶜ.indicator Φ t ∂μF +
        ((n * ((1 - absF (ϖ : F)) * μF.real (uniformizerBall ϖ 0)) : ℝ) : ℂ) *
          kpRankOneInnerValue ϖ n μF χ E T M (-(M : ℤ)) := by
    conv_lhs => rw [hsplit]
    rw [integral_add' (hint.indicator hm1) (hint.indicator hm2), hSh,
      integral_compl_uniformizerBall_outer hϖ μF χ E T M hn0]
  rw [sub_mul, one_mul]
  linear_combination hI

include hϖ in
/-- The ball part of the outer integral as a sum over the shells `ord t = 1 - M + k`. -/
theorem integral_uniformizerBall_outer
    (hint : Integrable (kpRankOneOuterIntegrand ϖ hϖ n μF χ E T M) μF) :
    ∫ t, (uniformizerBall ϖ (1 - M)).indicator (kpRankOneOuterIntegrand ϖ hϖ n μF χ E T M) t ∂μF =
      (((1 - absF (ϖ : F)) * μF.real (uniformizerBall ϖ 0) : ℝ) : ℂ) *
        ∑' k : ℕ, kpRankOneInnerValue ϖ n μF χ E T M (1 - M + k) := by
  classical
  set Φ := kpRankOneOuterIntegrand ϖ hϖ n μF χ E T M with hΦ
  set S : ℕ → Set F := fun k => residueShell ϖ 1 (1 - M + k) with hS
  have hΦ0 : Φ 0 = 0 := by
    rw [hΦ]
    unfold kpRankOneOuterIntegrand
    simp
  have hmemS : ∀ t : F, t ≠ 0 → (t ∈ uniformizerBall ϖ (1 - M) ↔ ∃ k : ℕ, t ∈ S k) := by
    intro t ht
    have key := units_mem_uniformizerBall_iff hϖ (Units.mk0 t ht) (1 - M)
    simp only [Units.val_mk0] at key
    rw [key]
    constructor
    · intro h
      refine ⟨(ord hϖ (Units.mk0 t ht) - (1 - M)).toNat, ?_⟩
      show ((Units.mk0 t ht : Fˣ) : F) ∈ residueShell ϖ 1 _
      rw [units_mem_residueShell_iff hϖ]
      constructor <;> push_cast <;> omega
    · rintro ⟨k, hk⟩
      have h := (units_mem_residueShell_iff hϖ 1 _ (Units.mk0 t ht)).mp hk
      omega
  have hU : (uniformizerBall ϖ (1 - M)).indicator Φ = (⋃ k, S k).indicator Φ := by
    funext t
    by_cases ht : t = 0
    · subst ht
      simp [Set.indicator_apply, hΦ0]
    · have h := hmemS t ht
      by_cases h1 : t ∈ uniformizerBall ϖ (1 - M)
      · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (Set.mem_iUnion.mpr (h.mp h1))]
      · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem
          (fun h2 => h1 (h.mpr (Set.mem_iUnion.mp h2)))]
  have hm : ∀ k, MeasurableSet (S k) := fun k => measurableSet_residueShell _ _
  have hd : Pairwise (Function.onFun Disjoint S) := by
    intro k k' hkk'
    rw [Function.onFun, Set.disjoint_left]
    intro t hk hk'
    have ht := ne_zero_of_mem_residueShell hk
    have h1 := (units_mem_residueShell_iff hϖ 1 _ (Units.mk0 t ht)).mp hk
    have h2 := (units_mem_residueShell_iff hϖ 1 _ (Units.mk0 t ht)).mp hk'
    apply hkk'
    push_cast at h1 h2
    omega
  rw [hU, integral_indicator (MeasurableSet.iUnion hm), integral_iUnion hm hd hint.integrableOn,
    ← tsum_mul_left]
  congr 1
  funext k
  rw [setIntegral_residueShell_kpRankOneOuterIntegrand hϖ μF χ E T M _ 1 (fun k' hk1 hk2 => by
    have : k' = 1 - M + k := by push_cast at hk2; omega
    rw [this]), Nat.cast_one, one_mul]

include hϖ in
open Classical in
/-- **The outer integral.** With `E_Q = 1 - T⁻¹` for `χ` unramified and `1` otherwise,
    `E_Q ∫ Φ = E_Q (1 - |ϖ|) μ(𝒪) ∑_k V(1 - M + k) + [χ unramified] n (1 - |ϖ|) μ(𝒪) μ(𝒪^{×n})`. -/
theorem kpRankOne_mul_integral_outer (hn0 : n ≠ 0)
    (hint : Integrable (kpRankOneOuterIntegrand ϖ hϖ n μF χ E T M) μF) :
    (if ∀ a : Fˣ, 𝒱 (a : F) = 1 → χ a = 1 then 1 - ((T⁻¹ : ℂˣ) : ℂ) else 1) *
        ∫ t, kpRankOneOuterIntegrand ϖ hϖ n μF χ E T M t ∂μF =
      (if ∀ a : Fˣ, 𝒱 (a : F) = 1 → χ a = 1 then 1 - ((T⁻¹ : ℂˣ) : ℂ) else 1) *
          ((((1 - absF (ϖ : F)) * μF.real (uniformizerBall ϖ 0) : ℝ) : ℂ) *
            ∑' k : ℕ, kpRankOneInnerValue ϖ n μF χ E T M (1 - M + k)) +
        (if ∀ a : Fˣ, 𝒱 (a : F) = 1 → χ a = 1 then
          ((n * ((1 - absF (ϖ : F)) * μF.real (uniformizerBall ϖ 0)) : ℝ) : ℂ) *
            (μF.real (unitPowerSet F n) : ℂ) else 0) := by
  set Φ := kpRankOneOuterIntegrand ϖ hϖ n μF χ E T M with hΦ
  have hmB : MeasurableSet (uniformizerBall ϖ (1 - M)) := measurableSet_uniformizerBall (ϖ := ϖ) _
  have hsum : ∫ t, Φ t ∂μF = ∫ t, (uniformizerBall ϖ (1 - M)).indicator Φ t ∂μF +
      ∫ t, (uniformizerBall ϖ (1 - M))ᶜ.indicator Φ t ∂μF := by
    rw [integral_indicator hmB, integral_indicator hmB.compl, integral_add_compl hmB hint]
  rw [hsum, mul_add, integral_uniformizerBall_outer hϖ μF χ E T M hint]
  congr 1
  split_ifs with hunr
  · rw [sub_inv_mul_integral_compl_outer hϖ μF χ E T M hn0 hint]
    congr 1
    unfold kpRankOneInnerValue
    have h1 : ¬ (1 ≤ (M : ℤ) + -(M : ℤ)) := by omega
    rw [ite_eq_right h1, ite_eq_left hunr]
    simp
  · rw [one_mul]
    have hzero : (uniformizerBall ϖ (1 - M))ᶜ.indicator Φ = 0 := by
      funext t
      by_cases ht : t ∈ uniformizerBall ϖ (1 - M)
      · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr ht), Pi.zero_apply]
      · have ht0 : t ≠ 0 := fun h0 => ht (h0 ▸ zero_mem_uniformizerBall (ϖ := ϖ) _)
        rw [Set.indicator_of_mem (Set.mem_compl ht), Pi.zero_apply, hΦ,
          kpRankOneOuterIntegrand_of_ne_zero hϖ μF χ E T M ht0]
        have hord := (units_mem_uniformizerBall_iff hϖ (Units.mk0 t ht0) (1 - M)).not.mp ht
        push Not at hord
        unfold kpRankOneInnerValue
        have h1 : ¬ (1 ≤ (M : ℤ) + ord hϖ (Units.mk0 t ht0)) := by omega
        rw [ite_eq_right h1, ite_eq_right hunr, mul_zero]
    rw [hzero]
    simp

end OuterValue

end Langlands.KazhdanPatterson
