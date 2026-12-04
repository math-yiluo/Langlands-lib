import Langlands.Covering.KazhdanPatterson.KPRegularizedIntegral

/-! # The kernel of the rank-one composite constant: reduction and the ramified case -/

noncomputable section

open MeasureTheory
open scoped NNReal Topology

namespace Langlands.KazhdanPatterson

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

local notation "‖" x "‖ₐ" => LocalField.residueNormalizedAbsoluteValue F x

/-! ### Definitions -/

section Definitions

variable (n : ℕ) (χ : Fˣ →* ℂˣ)

open Classical in
/-- The function `ψ` with `ψ(yⁿ) = χ(y)⁻¹` on `n`-th powers of units, and `ψ = 0` off them. -/
def kpPowerValue (u : F) : ℂ :=
  if h : ∃ y : Fˣ, (y : F) ^ n = u then ((χ h.choose : ℂˣ) : ℂ)⁻¹ else 0

/-- The multiplier `y ↦ |y|^{-n} χ(y)⁻¹`. -/
def kpRootMultiplier (y : Fˣ) : ℂ :=
  (((‖(y : F)‖ₐ ^ n : ℝ) : ℂ))⁻¹ * ((χ y : ℂˣ) : ℂ)⁻¹

/-- The kernel `(t, s) ↦ |d|⁻¹ ψ(d)` on `|t / d| ≤ ρ`, where `d = 1 + t s`, and `0` elsewhere. -/
def kpRootKernel (ρ : ℝ) (t s : F) : ℂ :=
  if ‖t * (1 + t * s)⁻¹‖ₐ ≤ ρ then
    (((‖1 + t * s‖ₐ)⁻¹ : ℝ) : ℂ) * kpPowerValue n χ (1 + t * s)
  else 0

/-- The function `u ↦ |u|⁻¹ ψ(u)` on `|u - 1| ≤ r |u|`, and `0` elsewhere. -/
def kpRootShell (r : ℝ) (u : F) : ℂ :=
  if ‖u - 1‖ₐ ≤ r * ‖u‖ₐ then (((‖u‖ₐ)⁻¹ : ℝ) : ℂ) * kpPowerValue n χ u else 0

variable [MeasurableSpace F] [BorelSpace F] (μ : Measure F) [μ.IsAddHaarMeasure]

/-- The inner regularized integral `s ↦ L_κ(t ↦ Φ_ρ(t, s))`, with `κ(y) = |y|^{-n} χ(y)⁻¹`. -/
def kpRootKernelInner (ρ : ℝ) (s : F) : ℂ :=
  kpRegularizedIntegral μ n (kpRootMultiplier n χ) (fun t => kpRootKernel n χ ρ t s)

/-- The double regularized integral `L_{κ'}(s ↦ L_κ(t ↦ Φ_ρ(t, s)))`, with
`κ'(y) = |y|^{-n} χ(y)`. -/
def kpRootKernelConstant (ρ : ℝ) : ℂ :=
  kpRegularizedIntegral μ n (kpRootMultiplier n χ⁻¹) (kpRootKernelInner n χ μ ρ)

end Definitions

/-! ### The power character `ψ` and the multiplier -/

section Values

variable {n : ℕ} {χ : Fˣ →* ℂˣ}

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem kpPowerValue_pow (hχ : ∀ y : Fˣ, y ^ n = 1 → χ y = 1) (y : Fˣ) :
    kpPowerValue n χ ((y : F) ^ n) = ((χ y : ℂˣ) : ℂ)⁻¹ := by
  have h : ∃ y' : Fˣ, (y' : F) ^ n = (y : F) ^ n := ⟨y, rfl⟩
  rw [kpPowerValue, dite_eq_left h]
  have hz : (h.choose * y⁻¹) ^ n = 1 := by
    ext
    rw [Units.val_pow_eq_pow_val, Units.val_mul, mul_pow, h.choose_spec, Units.val_inv_eq_inv_val,
      inv_pow, mul_inv_cancel₀ (pow_ne_zero _ y.ne_zero), Units.val_one]
  have h₁ := hχ _ hz
  rw [map_mul, map_inv, mul_inv_eq_one] at h₁
  rw [h₁]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem kpPowerValue_of_not {u : F} (h : ¬ ∃ y : Fˣ, (y : F) ^ n = u) :
    kpPowerValue n χ u = 0 := by
  rw [kpPowerValue, dite_eq_right h]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem kpPowerValue_zero : kpPowerValue n χ 0 = 0 :=
  kpPowerValue_of_not fun ⟨y, hy⟩ => pow_ne_zero n y.ne_zero hy

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem kpPowerValue_one (hχ : ∀ y : Fˣ, y ^ n = 1 → χ y = 1) : kpPowerValue n χ 1 = 1 := by
  have h := kpPowerValue_pow hχ 1
  rwa [Units.val_one, one_pow, map_one, Units.val_one, inv_one] at h

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem kpPowerValue_pow_mul (hχ : ∀ y : Fˣ, y ^ n = 1 → χ y = 1) (y : Fˣ) (u : F) :
    kpPowerValue n χ ((y : F) ^ n * u) = ((χ y : ℂˣ) : ℂ)⁻¹ * kpPowerValue n χ u := by
  by_cases h : ∃ w : Fˣ, (w : F) ^ n = u
  · obtain ⟨w, rfl⟩ := h
    rw [← mul_pow, ← Units.val_mul, kpPowerValue_pow hχ, kpPowerValue_pow hχ, map_mul,
      Units.val_mul, mul_inv]
  · have h' : ¬ ∃ w : Fˣ, (w : F) ^ n = (y : F) ^ n * u := by
      rintro ⟨w, hw⟩
      apply h
      refine ⟨w * y⁻¹, ?_⟩
      rw [Units.val_mul, mul_pow, hw, Units.val_inv_eq_inv_val, inv_pow, mul_comm,
        inv_mul_cancel_left₀ (pow_ne_zero _ y.ne_zero)]
    rw [kpPowerValue_of_not h, kpPowerValue_of_not h', mul_zero]

theorem kpRootMultiplier_inv_apply (y : Fˣ) :
    kpRootMultiplier n χ⁻¹ y = (((‖(y : F)‖ₐ ^ n : ℝ) : ℂ))⁻¹ * ((χ y : ℂˣ) : ℂ) := by
  rw [kpRootMultiplier, MonoidHom.inv_apply, Units.val_inv_eq_inv_val, inv_inv]

theorem kpRootMultiplier_of_residueAbs_eq_one {y : Fˣ} (hy : ‖(y : F)‖ₐ = 1) :
    kpRootMultiplier n χ y = ((χ y : ℂˣ) : ℂ)⁻¹ := by
  rw [kpRootMultiplier, hy, one_pow, Complex.ofReal_one, inv_one, one_mul]

theorem kpScaleFactor_kpRootMultiplier (y : Fˣ) :
    kpScaleFactor n (kpRootMultiplier n χ) y =
      (((‖(y : F)‖ₐ ^ n : ℝ) : ℂ))⁻¹ * (1 - ((χ y : ℂˣ) : ℂ)⁻¹) := by
  rw [kpScaleFactor, kpRootMultiplier, Complex.ofReal_inv]
  ring

theorem kpScaleFactor_kpRootMultiplier_ne_zero {y : Fˣ} (hy : χ y ≠ 1) :
    kpScaleFactor n (kpRootMultiplier n χ) y ≠ 0 := by
  rw [kpScaleFactor_kpRootMultiplier]
  have h₁ : (((‖(y : F)‖ₐ ^ n : ℝ) : ℂ)) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    exact pow_ne_zero _ ((AbsoluteValue.pos_iff _).mpr y.ne_zero).ne'
  have h₂ : (1 : ℂ) - ((χ y : ℂˣ) : ℂ)⁻¹ ≠ 0 := by
    rw [sub_ne_zero, ne_comm, inv_ne_one]
    exact fun h => hy (Units.val_eq_one.mp h)
  exact mul_ne_zero (inv_ne_zero h₁) h₂

theorem exists_kpScaleFactor_kpRootMultiplier_ne_zero (hχ : ∃ y : Fˣ, χ y ≠ 1) :
    ∃ y : Fˣ, kpScaleFactor n (kpRootMultiplier n χ) y ≠ 0 :=
  let ⟨y, hy⟩ := hχ
  ⟨y, kpScaleFactor_kpRootMultiplier_ne_zero hy⟩

theorem exists_kpScaleFactor_kpRootMultiplier_inv_ne_zero (hχ : ∃ y : Fˣ, χ y ≠ 1) :
    ∃ y : Fˣ, kpScaleFactor n (kpRootMultiplier n χ⁻¹) y ≠ 0 := by
  obtain ⟨y, hy⟩ := hχ
  refine ⟨y, kpScaleFactor_kpRootMultiplier_ne_zero ?_⟩
  rw [MonoidHom.inv_apply, ne_eq, inv_eq_one]
  exact hy

end Values

/-! ### Elementary properties of the kernel -/

section Kernel

variable {n : ℕ} {χ : Fˣ →* ℂˣ}

theorem residueAbs_neg_one : ‖(-1 : F)‖ₐ = 1 := by
  rw [AbsoluteValue.map_neg, map_one]

theorem residueAbs_sub_one_le (u : F) : ‖u - 1‖ₐ ≤ max ‖u‖ₐ 1 := by
  have h := LocalField.residueNormalizedAbsoluteValue_add_le_max F u (-1)
  rwa [← sub_eq_add_neg, residueAbs_neg_one] at h

/-- An element at distance less than `1` from `1` has absolute value `1`. -/
theorem residueAbs_eq_one_of_sub_one_lt {u : F} (h : ‖u - 1‖ₐ < 1) : ‖u‖ₐ = 1 := by
  have h₁ : ‖(1 : F) + (u - 1)‖ₐ = ‖(1 : F)‖ₐ :=
    residueAbs_add_eq_of_lt (by rwa [map_one])
  rwa [add_sub_cancel, map_one] at h₁

/-- Normalization of the radius: rescaling `(t, s) ↦ (a t, a⁻¹ s)` moves the radius `|a|` to `1`. -/
theorem kpRootKernel_mul_mul {a : F} (ha : a ≠ 0) (t s : F) :
    kpRootKernel n χ ‖a‖ₐ (a * t) (a⁻¹ * s) = kpRootKernel n χ 1 t s := by
  have hts : a * t * (a⁻¹ * s) = t * s := by
    rw [mul_mul_mul_comm, mul_inv_cancel₀ ha, one_mul]
  have ha' : 0 < ‖a‖ₐ := (AbsoluteValue.pos_iff _).mpr ha
  have hc : ‖a * t * (1 + t * s)⁻¹‖ₐ ≤ ‖a‖ₐ ↔ ‖t * (1 + t * s)⁻¹‖ₐ ≤ 1 := by
    rw [mul_assoc, map_mul]
    exact mul_le_iff_le_one_right ha'
  unfold kpRootKernel
  rw [hts]
  by_cases h : ‖t * (1 + t * s)⁻¹‖ₐ ≤ 1
  · rw [ite_eq_left (hc.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt hc.mp h), ite_eq_right h]

/-- In the variable `u = 1 + t s`, the kernel at `s ≠ 0` is the shell function of radius `|s|`. -/
theorem kpRootKernel_shell {s : F} (hs : s ≠ 0) (u : F) :
    kpRootKernel n χ 1 (s⁻¹ * (u + -1)) s = kpRootShell n χ ‖s‖ₐ u := by
  have hd : 1 + s⁻¹ * (u + -1) * s = u := by
    rw [mul_comm s⁻¹, mul_assoc, inv_mul_cancel₀ hs, mul_one]
    ring
  unfold kpRootKernel kpRootShell
  rw [hd, ← sub_eq_add_neg]
  by_cases hu : u = 0
  · subst hu
    have h₁ : ¬ ‖(0 : F) - 1‖ₐ ≤ ‖s‖ₐ * ‖(0 : F)‖ₐ := by
      rw [zero_sub, residueAbs_neg_one, map_zero, mul_zero]
      exact not_le.mpr one_pos
    rw [ite_eq_right h₁, kpPowerValue_zero, mul_zero]
    split_ifs <;> rfl
  · have hs' : 0 < ‖s‖ₐ := (AbsoluteValue.pos_iff _).mpr hs
    have hu' : 0 < ‖u‖ₐ := (AbsoluteValue.pos_iff _).mpr hu
    have hc : ‖s⁻¹ * (u - 1) * u⁻¹‖ₐ ≤ 1 ↔ ‖u - 1‖ₐ ≤ ‖s‖ₐ * ‖u‖ₐ := by
      have he : ‖s‖ₐ⁻¹ * ‖u - 1‖ₐ * ‖u‖ₐ⁻¹ = ‖u - 1‖ₐ / (‖s‖ₐ * ‖u‖ₐ) := by
        rw [div_eq_mul_inv, mul_inv]
        ring
      rw [map_mul, map_mul, map_inv₀, map_inv₀, he, div_le_one (mul_pos hs' hu')]
    by_cases h : ‖u - 1‖ₐ ≤ ‖s‖ₐ * ‖u‖ₐ
    · rw [ite_eq_left (hc.mpr h), ite_eq_left h]
    · rw [ite_eq_right (mt hc.mp h), ite_eq_right h]

/-- At `s = 0` the kernel is the indicator of the unit ball. -/
theorem kpRootKernel_zero_right (hχ : ∀ y : Fˣ, y ^ n = 1 → χ y = 1) (t : F) :
    kpRootKernel n χ 1 t 0 = {x : F | ‖x‖ₐ ≤ 1}.indicator (fun _ => (1 : ℂ)) t := by
  unfold kpRootKernel
  rw [mul_zero, add_zero, inv_one, mul_one, map_one, inv_one, Complex.ofReal_one, one_mul,
    kpPowerValue_one hχ]
  by_cases h : ‖t‖ₐ ≤ 1
  · rw [ite_eq_left h, Set.indicator_of_mem (show t ∈ {x : F | ‖x‖ₐ ≤ 1} from h)]
  · rw [ite_eq_right h, Set.indicator_of_notMem (show t ∉ {x : F | ‖x‖ₐ ≤ 1} from h)]

/-- For `r ≥ 1` the shell condition only involves `|u|`. -/
theorem kpRootShell_of_one_le {r : ℝ} (hr : 1 ≤ r) (u : F) :
    kpRootShell n χ r u =
      if 1 ≤ r * ‖u‖ₐ then (((‖u‖ₐ)⁻¹ : ℝ) : ℂ) * kpPowerValue n χ u else 0 := by
  have hc : ‖u - 1‖ₐ ≤ r * ‖u‖ₐ ↔ 1 ≤ r * ‖u‖ₐ := by
    have hu0 : 0 ≤ ‖u‖ₐ := AbsoluteValue.nonneg _ u
    constructor
    · intro h
      by_contra h'
      rw [not_le] at h'
      have hu : ‖u‖ₐ < 1 := lt_of_le_of_lt (le_mul_of_one_le_left hu0 hr) h'
      have h₁ : ‖(-1 : F) + u‖ₐ = ‖(-1 : F)‖ₐ := residueAbs_add_eq_of_lt (by rwa [residueAbs_neg_one])
      rw [neg_add_eq_sub, residueAbs_neg_one] at h₁
      linarith
    · intro h
      exact (residueAbs_sub_one_le u).trans (max_le (le_mul_of_one_le_left hu0 hr) h)
  unfold kpRootShell
  by_cases h : 1 ≤ r * ‖u‖ₐ
  · rw [ite_eq_left (hc.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt hc.mp h), ite_eq_right h]

/-- For `r ≥ 1` the shell function is homogeneous under `n`-th powers of units of absolute
value `1`. -/
theorem kpRootShell_pow_mul_of_one_le (hχ : ∀ y : Fˣ, y ^ n = 1 → χ y = 1) {r : ℝ} (hr : 1 ≤ r)
    {y : Fˣ} (hy : ‖(y : F)‖ₐ = 1) (u : F) :
    kpRootShell n χ r ((y : F) ^ n * u) = kpRootMultiplier n χ y * kpRootShell n χ r u := by
  have hyu : ‖(y : F) ^ n * u‖ₐ = ‖u‖ₐ := by
    rw [map_mul, map_pow, hy, one_pow, one_mul]
  rw [kpRootShell_of_one_le hr, kpRootShell_of_one_le hr, hyu, kpPowerValue_pow_mul hχ,
    kpRootMultiplier_of_residueAbs_eq_one hy]
  split_ifs <;> ring

/-- For `r < 1` the shell function lives on the units `1 + B(r)`. -/
theorem kpRootShell_of_lt_one {r : ℝ} (hr : r < 1) (u : F) :
    kpRootShell n χ r u = if ‖u - 1‖ₐ ≤ r then kpPowerValue n χ u else 0 := by
  have hc : ‖u - 1‖ₐ ≤ r * ‖u‖ₐ → ‖u‖ₐ = 1 := by
    intro h
    by_cases hu : ‖u‖ₐ ≤ 1
    · apply residueAbs_eq_one_of_sub_one_lt
      apply lt_of_le_of_lt h
      by_cases hr0 : r ≤ 0
      · exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg hr0 (AbsoluteValue.nonneg _ u))
          one_pos
      · exact lt_of_le_of_lt (mul_le_of_le_one_right (le_of_lt (not_le.mp hr0)) hu) hr
    · rw [not_le] at hu
      have h₁ : ‖u + (-1 : F)‖ₐ = ‖u‖ₐ := residueAbs_add_eq_of_lt (by rwa [residueAbs_neg_one])
      rw [← sub_eq_add_neg] at h₁
      rw [h₁] at h
      have : 1 ≤ r := by
        by_contra h'
        rw [not_le] at h'
        have := mul_lt_mul_of_pos_right h' (lt_trans one_pos hu)
        linarith
      linarith
  have hc' : ‖u - 1‖ₐ ≤ r → ‖u‖ₐ = 1 := fun h =>
    residueAbs_eq_one_of_sub_one_lt (lt_of_le_of_lt h hr)
  unfold kpRootShell
  by_cases h : ‖u - 1‖ₐ ≤ r
  · have hu := hc' h
    rw [ite_eq_left (by rwa [hu, mul_one]), ite_eq_left h, hu, inv_one, Complex.ofReal_one,
      one_mul]
  · have h' : ¬ ‖u - 1‖ₐ ≤ r * ‖u‖ₐ := fun h' => h (by rwa [hc h', mul_one] at h')
    rw [ite_eq_right h', ite_eq_right h]

end Kernel

/-! ### Regularized integrals -/

section Integrals

variable {n : ℕ} {χ : Fˣ →* ℂˣ}
variable [MeasurableSpace F] [BorelSpace F] (μ : Measure F) [μ.IsAddHaarMeasure]

omit [Field F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [ValuativeRel F]
  [μ.IsAddHaarMeasure] [BorelSpace F] in
/-- An integral of a pointwise nonnegative real function is a nonnegative real number. -/
theorem exists_nonneg_integral_eq {f : F → ℂ} (hf : ∀ u, ∃ x : ℝ, 0 ≤ x ∧ f u = x) :
    ∃ x : ℝ, 0 ≤ x ∧ ∫ u, f u ∂μ = x := by
  have hfe : ∫ u, f u ∂μ = ∫ u, (((f u).re : ℝ) : ℂ) ∂μ := by
    apply integral_congr_ae
    filter_upwards with u
    obtain ⟨x, -, hx⟩ := hf u
    rw [hx, Complex.ofReal_re]
  refine ⟨∫ u, (f u).re ∂μ, integral_nonneg fun u => ?_, by rw [hfe, integral_complex_ofReal]⟩
  obtain ⟨x, hx0, hx⟩ := hf u
  rw [hx, Complex.ofReal_re]
  exact hx0

/-- Normalization of the radius: the double regularized integral at radius `|a|` equals that at
radius `1`, and the regularizability transfers. -/
theorem kpRootKernel_normalize {a : F} (ha : a ≠ 0)
    (hreg : ∀ s, IsKPRegularizable n (kpRootMultiplier n χ) (fun t => kpRootKernel n χ ‖a‖ₐ t s))
    (hG : IsKPRegularizable n (kpRootMultiplier n χ⁻¹) (kpRootKernelInner n χ μ ‖a‖ₐ)) :
    (∀ s, IsKPRegularizable n (kpRootMultiplier n χ) (fun t => kpRootKernel n χ 1 t s)) ∧
      IsKPRegularizable n (kpRootMultiplier n χ⁻¹) (kpRootKernelInner n χ μ 1) ∧
      kpRootKernelConstant n χ μ ‖a‖ₐ = kpRootKernelConstant n χ μ 1 := by
  have ha' : 0 < ‖a‖ₐ := (AbsoluteValue.pos_iff _).mpr ha
  have h₁ : ∀ s, (fun t => kpRootKernel n χ 1 t s) =
      fun t => kpRootKernel n χ ‖a‖ₐ (a * t) (a⁻¹ * s) := fun s =>
    funext fun t => (kpRootKernel_mul_mul ha t s).symm
  have hreg₁ : ∀ s, IsKPRegularizable n (kpRootMultiplier n χ)
      (fun t => kpRootKernel n χ 1 t s) := fun s => by
    rw [h₁ s]
    exact (hreg (a⁻¹ * s)).comp_mul ha
  have hinner : kpRootKernelInner n χ μ 1 =
      fun s => (((‖a‖ₐ)⁻¹ : ℝ) : ℂ) * kpRootKernelInner n χ μ ‖a‖ₐ (a⁻¹ * s) := by
    funext s
    unfold kpRootKernelInner
    rw [h₁ s]
    exact kpRegularizedIntegral_comp_mul (hreg (a⁻¹ * s)) ha
  refine ⟨hreg₁, ?_, ?_⟩
  · rw [hinner]
    exact (hG.comp_mul (inv_ne_zero ha)).const_mul _
  · unfold kpRootKernelConstant
    rw [hinner, kpRegularizedIntegral_const_mul (hG.comp_mul (inv_ne_zero ha)),
      kpRegularizedIntegral_comp_mul hG (inv_ne_zero ha), map_inv₀, inv_inv, ← mul_assoc,
      ← Complex.ofReal_mul, inv_mul_cancel₀ ha'.ne', Complex.ofReal_one, one_mul]

/-- At `s ≠ 0` the inner integral is `|s|⁻¹` times the regularized integral of the shell function
of radius `|s|`. -/
theorem kpRootKernelInner_eq_shell (hn : n ≠ 0) {s : F} (hs : s ≠ 0)
    (hreg : IsKPRegularizable n (kpRootMultiplier n χ) (fun t => kpRootKernel n χ 1 t s)) :
    IsKPRegularizable n (kpRootMultiplier n χ) (kpRootShell n χ ‖s‖ₐ) ∧
      kpRootKernelInner n χ μ 1 s = (((‖s‖ₐ)⁻¹ : ℝ) : ℂ) *
        kpRegularizedIntegral μ n (kpRootMultiplier n χ) (kpRootShell n χ ‖s‖ₐ) := by
  have hs' : 0 < ‖s‖ₐ := (AbsoluteValue.pos_iff _).mpr hs
  have h₁ := hreg.comp_mul (inv_ne_zero hs)
  have hshell : kpRootShell n χ ‖s‖ₐ = fun u => kpRootKernel n χ 1 (s⁻¹ * (u + -1)) s :=
    funext fun u => (kpRootKernel_shell hs u).symm
  refine ⟨?_, ?_⟩
  · rw [hshell]
    exact h₁.comp_add hn (-1)
  · rw [hshell, kpRegularizedIntegral_comp_add h₁ hn (-1),
      kpRegularizedIntegral_comp_mul hreg (inv_ne_zero hs), map_inv₀, inv_inv, ← mul_assoc,
      ← Complex.ofReal_mul, inv_mul_cancel₀ hs'.ne', Complex.ofReal_one, one_mul]
    rfl

omit [BorelSpace F] in
/-- The unit ball has positive finite measure. -/
theorem measureReal_residueAbsBall_one_pos : 0 < μ.real {x : F | ‖x‖ₐ ≤ 1} := by
  rw [measureReal_def]
  apply ENNReal.toReal_pos
  · apply ne_of_gt
    apply Measure.measure_pos_of_mem_nhds μ (x := (0 : F))
    have hopen : IsOpen {x : F | ‖x‖ₐ < 1} := isOpen_lt continuous_residueAbs continuous_const
    have h0 : (0 : F) ∈ {x : F | ‖x‖ₐ < 1} := by
      simp only [Set.mem_ofPred_eq, map_zero]
      exact one_pos
    exact Filter.mem_of_superset (hopen.mem_nhds h0) fun x (hx : ‖x‖ₐ < 1) =>
      show ‖x‖ₐ ≤ 1 from le_of_lt hx
  · exact ((isCompact_residueAbsBall 1).measure_lt_top).ne

/-- The inner integral at `s = 0` is the measure of the unit ball. -/
theorem kpRootKernelInner_zero (hχ : ∀ y : Fˣ, y ^ n = 1 → χ y = 1) (hχ₁ : ∃ y : Fˣ, χ y ≠ 1)
    (hreg : IsKPRegularizable n (kpRootMultiplier n χ) (fun t => kpRootKernel n χ 1 t 0)) :
    kpRootKernelInner n χ μ 1 0 = ((μ.real {x : F | ‖x‖ₐ ≤ 1} : ℝ) : ℂ) := by
  have he : (fun t => kpRootKernel n χ 1 t 0) =
      {x : F | ‖x‖ₐ ≤ 1}.indicator (fun _ => (1 : ℂ)) :=
    funext fun t => kpRootKernel_zero_right hχ t
  have hi : Integrable (fun t => kpRootKernel n χ 1 t 0) μ := by
    rw [he]
    exact integrable_indicator_residueAbsBall μ continuous_const 1
  unfold kpRootKernelInner
  rw [kpRegularizedIntegral_eq_integral hreg hi
    (exists_kpScaleFactor_kpRootMultiplier_ne_zero hχ₁), he,
    integral_indicator_const _ (measurableSet_residueAbsBall 1), Complex.real_smul, mul_one]

end Integrals

/-! ### The ramified case -/

section Ramified

variable {n : ℕ} {χ : Fˣ →* ℂˣ}
variable [MeasurableSpace F] [BorelSpace F] (μ : Measure F) [μ.IsAddHaarMeasure]

/-- For `r ≥ 1` and a character nontrivial on the units, the shell integral vanishes: the
scale difference at a unit `y₀` with `χ(y₀) ≠ 1` is identically zero. -/
theorem kpRegularizedIntegral_kpRootShell_of_one_le (hχ : ∀ y : Fˣ, y ^ n = 1 → χ y = 1)
    {r : ℝ} (hr : 1 ≤ r) (hreg : IsKPRegularizable n (kpRootMultiplier n χ) (kpRootShell n χ r))
    {y₀ : Fˣ} (hy₀ : ‖(y₀ : F)‖ₐ = 1) (hχy₀ : χ y₀ ≠ 1) :
    kpRegularizedIntegral μ n (kpRootMultiplier n χ) (kpRootShell n χ r) = 0 := by
  rw [kpRegularizedIntegral_eq hreg (kpScaleFactor_kpRootMultiplier_ne_zero hχy₀)]
  have h : ∀ c, kpScaleDifference n (kpRootMultiplier n χ) y₀ (kpRootShell n χ r) c = 0 := by
    intro c
    rw [kpScaleDifference, kpRootShell_pow_mul_of_one_le hχ hr hy₀, sub_self]
  simp only [h, integral_zero, mul_zero]

/-- For `r < 1` the shell integral is a nonnegative real number: either the character `ψ` is
trivial on `(1 + B(r)) ∩ F^{×n}` and the integral is a measure, or the integral is invariant under
a multiplication that scales it by a factor `≠ 1`. -/
theorem exists_nonneg_kpRegularizedIntegral_kpRootShell (hχ : ∀ y : Fˣ, y ^ n = 1 → χ y = 1)
    (hχ₁ : ∃ y : Fˣ, χ y ≠ 1) {r : ℝ} (hr : r < 1)
    (hreg : IsKPRegularizable n (kpRootMultiplier n χ) (kpRootShell n χ r)) :
    ∃ x : ℝ, 0 ≤ x ∧
      kpRegularizedIntegral μ n (kpRootMultiplier n χ) (kpRootShell n χ r) = x := by
  have he : kpRootShell n χ r = {x : F | ‖x‖ₐ ≤ 1}.indicator (kpRootShell n χ r) := by
    funext u
    by_cases hu : ‖u‖ₐ ≤ 1
    · rw [Set.indicator_of_mem (show u ∈ {x : F | ‖x‖ₐ ≤ 1} from hu)]
    · rw [Set.indicator_of_notMem (show u ∉ {x : F | ‖x‖ₐ ≤ 1} from hu),
        kpRootShell_of_lt_one hr]
      have h₁ : ¬ ‖u - 1‖ₐ ≤ r := fun h =>
        hu (le_of_eq (residueAbs_eq_one_of_sub_one_lt (lt_of_le_of_lt h hr)))
      rw [ite_eq_right h₁]
  have hi : Integrable (kpRootShell n χ r) μ := by
    rw [he]
    exact integrable_indicator_residueAbsBall μ hreg.continuous 1
  rw [kpRegularizedIntegral_eq_integral hreg hi
    (exists_kpScaleFactor_kpRootMultiplier_ne_zero hχ₁)]
  by_cases hA : ∃ v : Fˣ, ‖(v : F) ^ n - 1‖ₐ ≤ r ∧ χ v ≠ 1
  · obtain ⟨v, hv, hχv⟩ := hA
    refine ⟨0, le_rfl, ?_⟩
    set w : F := (v : F) ^ n with hw
    have hw1 : ‖w‖ₐ = 1 := residueAbs_eq_one_of_sub_one_lt (lt_of_le_of_lt hv hr)
    have hw0 : w ≠ 0 := pow_ne_zero _ v.ne_zero
    have hmem : ∀ u : F, ‖w * u - 1‖ₐ ≤ r ↔ ‖u - 1‖ₐ ≤ r := by
      intro u
      have hwu : ‖w * (u - 1)‖ₐ = ‖u - 1‖ₐ := by rw [map_mul, hw1, one_mul]
      constructor
      · intro h
        have h₁ := LocalField.residueNormalizedAbsoluteValue_add_le_max F (w * u - 1) (-(w - 1))
        rw [AbsoluteValue.map_neg, show w * u - 1 + -(w - 1) = w * (u - 1) by ring, hwu] at h₁
        exact h₁.trans (max_le h hv)
      · intro h
        have h₁ := LocalField.residueNormalizedAbsoluteValue_add_le_max F (w * (u - 1)) (w - 1)
        rw [show w * (u - 1) + (w - 1) = w * u - 1 by ring, hwu] at h₁
        exact h₁.trans (max_le h hv)
    have hscale : ∀ u : F, kpRootShell n χ r (w * u) =
        ((χ v : ℂˣ) : ℂ)⁻¹ * kpRootShell n χ r u := by
      intro u
      rw [kpRootShell_of_lt_one hr, kpRootShell_of_lt_one hr]
      by_cases h : ‖u - 1‖ₐ ≤ r
      · rw [ite_eq_left ((hmem u).mpr h), ite_eq_left h, hw, kpPowerValue_pow_mul hχ]
      · rw [ite_eq_right (mt (hmem u).mp h), ite_eq_right h, mul_zero]
    have hI := integral_comp_mul_left_abs μ (kpRootShell n χ r) hw0
    simp only [hscale, integral_const_mul, hw1, inv_one, Complex.ofReal_one, one_mul] at hI
    have hc : ((χ v : ℂˣ) : ℂ)⁻¹ ≠ 1 := by
      rw [ne_eq, inv_eq_one]
      exact fun h => hχv (Units.val_eq_one.mp h)
    have h₂ : (((χ v : ℂˣ) : ℂ)⁻¹ - 1) * ∫ c, kpRootShell n χ r c ∂μ = 0 := by
      rw [sub_mul, hI, one_mul, sub_self]
    rw [Complex.ofReal_zero]
    exact (mul_eq_zero.mp h₂).resolve_left (sub_ne_zero.mpr hc)
  · push Not at hA
    apply exists_nonneg_integral_eq
    intro u
    rw [kpRootShell_of_lt_one hr]
    by_cases hu : ‖u - 1‖ₐ ≤ r
    · rw [ite_eq_left hu]
      by_cases hp : ∃ v : Fˣ, (v : F) ^ n = u
      · obtain ⟨v, rfl⟩ := hp
        refine ⟨1, zero_le_one, ?_⟩
        rw [kpPowerValue_pow hχ, hA v hu, Units.val_one, inv_one, Complex.ofReal_one]
      · exact ⟨0, le_rfl, by rw [kpPowerValue_of_not hp, Complex.ofReal_zero]⟩
    · exact ⟨0, le_rfl, by rw [ite_eq_right hu, Complex.ofReal_zero]⟩

/-- In the ramified case the inner integral is a nonnegative real number, vanishing for
`|s| ≥ 1`. -/
theorem exists_nonneg_kpRootKernelInner (hn : n ≠ 0) (hχ : ∀ y : Fˣ, y ^ n = 1 → χ y = 1)
    {y₀ : Fˣ} (hy₀ : ‖(y₀ : F)‖ₐ = 1) (hχy₀ : χ y₀ ≠ 1)
    (hreg : ∀ s, IsKPRegularizable n (kpRootMultiplier n χ) (fun t => kpRootKernel n χ 1 t s))
    (s : F) :
    ∃ x : ℝ, 0 ≤ x ∧ kpRootKernelInner n χ μ 1 s = x ∧ (1 ≤ ‖s‖ₐ → x = 0) := by
  by_cases hs : s = 0
  · subst hs
    refine ⟨μ.real {x : F | ‖x‖ₐ ≤ 1}, measureReal_nonneg,
      kpRootKernelInner_zero μ hχ ⟨y₀, hχy₀⟩ (hreg 0), fun h => ?_⟩
    rw [map_zero] at h
    exact absurd h (not_le.mpr one_pos)
  · obtain ⟨hsh, hG⟩ := kpRootKernelInner_eq_shell μ hn hs (hreg s)
    by_cases h1 : 1 ≤ ‖s‖ₐ
    · refine ⟨0, le_rfl, ?_, fun _ => rfl⟩
      rw [hG, kpRegularizedIntegral_kpRootShell_of_one_le μ hχ h1 hsh hy₀ hχy₀, mul_zero,
        Complex.ofReal_zero]
    · obtain ⟨x, hx0, hx⟩ :=
        exists_nonneg_kpRegularizedIntegral_kpRootShell μ hχ ⟨y₀, hχy₀⟩ (not_le.mp h1) hsh
      refine ⟨(‖s‖ₐ)⁻¹ * x, mul_nonneg (inv_nonneg.mpr (AbsoluteValue.nonneg _ s)) hx0, ?_,
        fun h => absurd h h1⟩
      rw [hG, hx, Complex.ofReal_mul]

/-- **The ramified case.** Let `n ≠ 0`, let `χ` be trivial on the `n`-th roots of unity and
nontrivial on the units, and assume the inner and outer regularizability hypotheses `hreg` and
`hG`. Then the double regularized integral of the kernel at radius `1` is a positive real number;
in particular it is nonzero. -/
theorem kpRootKernelConstant_ne_zero_of_ramified (hn : n ≠ 0)
    (hχ : ∀ y : Fˣ, y ^ n = 1 → χ y = 1) {y₀ : Fˣ} (hy₀ : ‖(y₀ : F)‖ₐ = 1) (hχy₀ : χ y₀ ≠ 1)
    (hreg : ∀ s, IsKPRegularizable n (kpRootMultiplier n χ) (fun t => kpRootKernel n χ 1 t s))
    (hG : IsKPRegularizable n (kpRootMultiplier n χ⁻¹) (kpRootKernelInner n χ μ 1)) :
    kpRootKernelConstant n χ μ 1 ≠ 0 := by
  have hpt := exists_nonneg_kpRootKernelInner μ hn hχ hy₀ hχy₀ hreg
  set G := kpRootKernelInner n χ μ 1 with hGdef
  set g : F → ℝ := fun s => (G s).re with hgdef
  have hGg : ∀ s, G s = ((g s : ℝ) : ℂ) := by
    intro s
    obtain ⟨x, -, hx, -⟩ := hpt s
    rw [hgdef]
    dsimp only
    rw [hx, Complex.ofReal_re]
  have hcomp : ∀ s, s ∉ {x : F | ‖x‖ₐ ≤ 1} → G s = 0 := by
    intro s hs
    obtain ⟨x, -, hx, h1⟩ := hpt s
    rw [hx, h1 (le_of_lt (not_le.mp hs)), Complex.ofReal_zero]
  have hGc : HasCompactSupport G :=
    HasCompactSupport.intro (isCompact_residueAbsBall 1) hcomp
  have hgc : HasCompactSupport g :=
    HasCompactSupport.intro (isCompact_residueAbsBall 1) fun s hs => by
      rw [hgdef]
      dsimp only
      rw [hcomp s hs, Complex.zero_re]
  have hgcont : Continuous g := Complex.continuous_re.comp hG.continuous
  have hg0 : 0 ≤ g := fun s => by
    obtain ⟨x, hx0, hx, -⟩ := hpt s
    rw [hgdef]
    dsimp only
    rw [hx, Complex.ofReal_re]
    exact hx0
  have hgne : g 0 ≠ 0 := by
    rw [hgdef]
    dsimp only
    rw [hGdef, kpRootKernelInner_zero μ hχ ⟨y₀, hχy₀⟩ (hreg 0), Complex.ofReal_re]
    exact (measureReal_residueAbsBall_one_pos μ).ne'
  have hpos : 0 < ∫ s, g s ∂μ := hgcont.integral_pos_of_hasCompactSupport_nonneg_nonzero hgc hg0 hgne
  have hint : Integrable G μ := hG.continuous.integrable_of_hasCompactSupport hGc
  unfold kpRootKernelConstant
  rw [← hGdef, kpRegularizedIntegral_eq_integral hG hint
    (exists_kpScaleFactor_kpRootMultiplier_inv_ne_zero ⟨y₀, hχy₀⟩)]
  have hI : ∫ s, G s ∂μ = ∫ s, ((g s : ℝ) : ℂ) ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall hGg)
  rw [hI, integral_complex_ofReal, Complex.ofReal_ne_zero]
  exact hpos.ne'

end Ramified

end Langlands.KazhdanPatterson

end
