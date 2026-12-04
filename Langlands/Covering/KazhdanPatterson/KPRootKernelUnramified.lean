import Langlands.Covering.KazhdanPatterson.KPUnitPowerMeasure
import Langlands.LocalField.NonzeroParameter

/-! # The kernel of the rank-one composite constant: the unramified case -/

noncomputable section

open MeasureTheory
open scoped NNReal ENNReal Topology

namespace Langlands.KazhdanPatterson

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

local notation "‖" x "‖ₐ" => LocalField.residueNormalizedAbsoluteValue F x
local notation "𝔮" => (LocalField.residueCardinality F : ℝ)

variable (F) in
/-- The chosen uniformizer of `F`, as a unit. -/
def kpUniformizerUnit : Fˣ :=
  Units.mk0 (LocalField.uniformizer F) (LocalField.uniformizer_ne_zero F)

theorem residueAbs_kpUniformizerUnit : ‖((kpUniformizerUnit F : Fˣ) : F)‖ₐ = 𝔮⁻¹ :=
  residueAbs_uniformizer

/-! ### Values of unramified characters -/

section Values

variable {n : ℕ} {χ : Fˣ →* ℂˣ}

/-- A character trivial on the units of absolute value `1` is trivial on the `n`-th roots of
unity. -/
theorem forall_pow_eq_one_of_unramified (hn : n ≠ 0)
    (hunr : ∀ y : Fˣ, ‖(y : F)‖ₐ = 1 → χ y = 1) : ∀ y : Fˣ, y ^ n = 1 → χ y = 1 := by
  intro y hy
  apply hunr
  apply residueAbs_eq_one_of_pow_eq_one hn
  rw [← Units.val_pow_eq_pow_val, hy, Units.val_one]

/-- For an unramified character, the function `ψ` is the indicator of the `n`-th powers of units
of absolute value `1` on the elements of absolute value `1`. -/
theorem kpPowerValue_of_residueAbs_eq_one (hn : n ≠ 0)
    (hunr : ∀ y : Fˣ, ‖(y : F)‖ₐ = 1 → χ y = 1) {u : F} (hu : ‖u‖ₐ = 1) :
    kpPowerValue n χ u = (kpUnitPowerSet F n).indicator (fun _ => (1 : ℂ)) u := by
  have hχ := forall_pow_eq_one_of_unramified hn hunr
  by_cases h : ∃ y : Fˣ, (y : F) ^ n = u
  · obtain ⟨y, rfl⟩ := h
    have hy : ‖(y : F)‖ₐ = 1 := by
      rw [map_pow] at hu
      exact (pow_eq_one_iff_of_nonneg (AbsoluteValue.nonneg _ _) hn).mp hu
    rw [kpPowerValue_pow hχ, hunr y hy, Units.val_one, inv_one,
      Set.indicator_of_mem (show (y : F) ^ n ∈ kpUnitPowerSet F n from ⟨y, hy, rfl⟩)]
  · rw [kpPowerValue_of_not h, Set.indicator_of_notMem]
    rintro ⟨y, -, hy⟩
    exact h ⟨y, hy⟩

/-- On `n`-th powers of units of absolute value `1`, the function `ψ` of an unramified character
is `1`. -/
theorem kpPowerValue_of_mem_kpUnitPowerSet (hn : n ≠ 0)
    (hunr : ∀ y : Fˣ, ‖(y : F)‖ₐ = 1 → χ y = 1) {u : F} (hu : u ∈ kpUnitPowerSet F n) :
    kpPowerValue n χ u = 1 := by
  rw [kpPowerValue_of_residueAbs_eq_one hn hunr (residueAbs_of_mem_kpUnitPowerSet hu),
    Set.indicator_of_mem hu]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem exists_pow_eq_of_kpPowerValue_ne_zero {u : F} (h : kpPowerValue n χ u ≠ 0) :
    ∃ y : Fˣ, (y : F) ^ n = u := by
  by_contra h'
  exact h (kpPowerValue_of_not h')

theorem kpRootMultiplier_kpUniformizerUnit :
    kpRootMultiplier n χ (kpUniformizerUnit F) =
      ((𝔮 ^ n : ℝ) : ℂ) * ((χ (kpUniformizerUnit F) : ℂˣ) : ℂ)⁻¹ := by
  rw [kpRootMultiplier, residueAbs_kpUniformizerUnit, inv_pow, Complex.ofReal_inv, inv_inv]

theorem kpRootMultiplier_inv_kpUniformizerUnit :
    kpRootMultiplier n χ⁻¹ (kpUniformizerUnit F) =
      ((𝔮 ^ n : ℝ) : ℂ) * ((χ (kpUniformizerUnit F) : ℂˣ) : ℂ) := by
  rw [kpRootMultiplier_inv_apply, residueAbs_kpUniformizerUnit, inv_pow, Complex.ofReal_inv,
    inv_inv]

theorem kpScaleFactor_kpRootMultiplier_kpUniformizerUnit :
    kpScaleFactor n (kpRootMultiplier n χ) (kpUniformizerUnit F) =
      ((𝔮 ^ n : ℝ) : ℂ) * (1 - ((χ (kpUniformizerUnit F) : ℂˣ) : ℂ)⁻¹) := by
  rw [kpScaleFactor_kpRootMultiplier, residueAbs_kpUniformizerUnit, inv_pow, Complex.ofReal_inv,
    inv_inv]

theorem kpScaleFactor_kpRootMultiplier_inv_kpUniformizerUnit :
    kpScaleFactor n (kpRootMultiplier n χ⁻¹) (kpUniformizerUnit F) =
      ((𝔮 ^ n : ℝ) : ℂ) * (1 - ((χ (kpUniformizerUnit F) : ℂˣ) : ℂ)) := by
  rw [kpScaleFactor_kpRootMultiplier, residueAbs_kpUniformizerUnit, inv_pow, Complex.ofReal_inv,
    inv_inv, MonoidHom.inv_apply, Units.val_inv_eq_inv_val, inv_inv]

end Values

/-! ### The shell functions of an unramified character -/

section Shell

variable {n : ℕ} {χ : Fˣ →* ℂˣ}

theorem residueAbs_kpUniformizerUnit_pow_mul (u : F) :
    ‖((kpUniformizerUnit F : Fˣ) : F) ^ n * u‖ₐ = 𝔮⁻¹ ^ n * ‖u‖ₐ := by
  rw [map_mul, map_pow, residueAbs_kpUniformizerUnit]

theorem residueCard_pow_mul_inv_pow : 𝔮 ^ n * 𝔮⁻¹ ^ n = 1 := by
  rw [← mul_pow, mul_inv_cancel₀ residueCard_pos.ne', one_pow]

theorem one_le_residueCard_pow : (1 : ℝ) ≤ 𝔮 ^ n :=
  one_le_pow₀ one_lt_residueCard.le

theorem residueCard_inv_pow_le_one : 𝔮⁻¹ ^ n ≤ 1 :=
  pow_le_one₀ residueCard_inv_pos.le residueCard_inv_lt_one.le

/-- For `r < 1` the shell function of an unramified character is the indicator of the `n`-th powers
of units of absolute value `1` in the ball `|u - 1| ≤ r`. -/
theorem kpRootShell_of_lt_one_of_unramified (hn : n ≠ 0)
    (hunr : ∀ y : Fˣ, ‖(y : F)‖ₐ = 1 → χ y = 1) {r : ℝ} (hr : r < 1) :
    kpRootShell n χ r =
      (kpUnitPowerSet F n ∩ {u : F | ‖u - 1‖ₐ ≤ r}).indicator (fun _ => (1 : ℂ)) := by
  funext u
  rw [kpRootShell_of_lt_one hr]
  by_cases hu : ‖u - 1‖ₐ ≤ r
  · rw [ite_eq_left hu, kpPowerValue_of_residueAbs_eq_one hn hunr
      (residueAbs_eq_one_of_sub_one_lt (lt_of_le_of_lt hu hr))]
    by_cases hW : u ∈ kpUnitPowerSet F n
    · rw [Set.indicator_of_mem hW,
        Set.indicator_of_mem (show u ∈ kpUnitPowerSet F n ∩ {u : F | ‖u - 1‖ₐ ≤ r} from ⟨hW, hu⟩)]
    · rw [Set.indicator_of_notMem hW, Set.indicator_of_notMem fun h => hW h.1]
  · rw [ite_eq_right hu, Set.indicator_of_notMem fun h => hu h.2]

/-- The scale difference at the uniformizer of the shell function for `1 ≤ r < qⁿ`: it is
`-qⁿ χ(ϖ)⁻¹` times the indicator of the `n`-th powers of units of absolute value `1`. -/
theorem kpScaleDifference_kpRootShell_of_unramified (hn : n ≠ 0)
    (hunr : ∀ y : Fˣ, ‖(y : F)‖ₐ = 1 → χ y = 1) {r : ℝ} (hr₁ : 1 ≤ r) (hr₂ : r < 𝔮 ^ n)
    (c : F) :
    kpScaleDifference n (kpRootMultiplier n χ) (kpUniformizerUnit F) (kpRootShell n χ r) c =
      -(((𝔮 ^ n : ℝ) : ℂ) * ((χ (kpUniformizerUnit F) : ℂˣ) : ℂ)⁻¹) *
        (kpUnitPowerSet F n).indicator (fun _ => (1 : ℂ)) c := by
  have hχ := forall_pow_eq_one_of_unramified hn hunr
  have hr0 : 0 < r := lt_of_lt_of_le one_pos hr₁
  have hq := one_lt_residueCard (F := F)
  have hqi := residueCard_inv_pos (F := F)
  unfold kpScaleDifference
  rw [kpRootMultiplier_kpUniformizerUnit, kpRootShell_of_one_le hr₁, kpRootShell_of_one_le hr₁,
    kpPowerValue_pow_mul hχ, residueAbs_kpUniformizerUnit_pow_mul]
  by_cases hψ : kpPowerValue n χ c = 0
  · have hc : c ∉ kpUnitPowerSet F n := fun hc => by
      rw [kpPowerValue_of_mem_kpUnitPowerSet hn hunr hc] at hψ
      exact one_ne_zero hψ
    rw [hψ, Set.indicator_of_notMem hc]
    simp
  · obtain ⟨y, rfl⟩ := exists_pow_eq_of_kpPowerValue_ne_zero hψ
    have hyn : ‖(y : F) ^ n‖ₐ = ‖(y : F)‖ₐ ^ n := map_pow _ _ _
    have hy0 : 0 ≤ ‖(y : F)‖ₐ := AbsoluteValue.nonneg _ _
    rcases le_or_gt ‖(y : F)‖ₐ 𝔮⁻¹ with h₁ | h₁
    · -- small elements: both terms vanish
      have hcle : ‖(y : F) ^ n‖ₐ ≤ 𝔮⁻¹ ^ n := by
        rw [hyn]
        exact pow_le_pow_left₀ hy0 h₁ n
      have hc₁ : r * ‖(y : F) ^ n‖ₐ < 1 := by
        calc r * ‖(y : F) ^ n‖ₐ ≤ r * 𝔮⁻¹ ^ n := mul_le_mul_of_nonneg_left hcle hr0.le
          _ < 𝔮 ^ n * 𝔮⁻¹ ^ n := mul_lt_mul_of_pos_right hr₂ (pow_pos hqi n)
          _ = 1 := residueCard_pow_mul_inv_pow
      have hc₂ : r * (𝔮⁻¹ ^ n * ‖(y : F) ^ n‖ₐ) < 1 :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_left (AbsoluteValue.nonneg _ _) residueCard_inv_pow_le_one) hr0.le) hc₁
      have hc : (y : F) ^ n ∉ kpUnitPowerSet F n := fun hc => by
        rw [residueAbs_of_mem_kpUnitPowerSet hc, mul_one] at hc₁
        linarith
      rw [ite_eq_right (not_le.mpr hc₁), ite_eq_right (not_le.mpr hc₂),
        Set.indicator_of_notMem hc]
      simp
    · rcases le_or_gt 𝔮 ‖(y : F)‖ₐ with h₂ | h₂
      · -- large elements: the two terms cancel
        have hcge : 𝔮 ^ n ≤ ‖(y : F) ^ n‖ₐ := by
          rw [hyn]
          exact pow_le_pow_left₀ residueCard_pos.le h₂ n
        have hc0 : 0 < ‖(y : F) ^ n‖ₐ := lt_of_lt_of_le (pow_pos residueCard_pos n) hcge
        have hc₁ : 1 ≤ r * ‖(y : F) ^ n‖ₐ :=
          one_le_mul_of_one_le_of_one_le hr₁ (one_le_residueCard_pow.trans hcge)
        have hc₂ : 1 ≤ r * (𝔮⁻¹ ^ n * ‖(y : F) ^ n‖ₐ) := by
          apply one_le_mul_of_one_le_of_one_le hr₁
          calc (1 : ℝ) = 𝔮⁻¹ ^ n * 𝔮 ^ n := by rw [mul_comm, residueCard_pow_mul_inv_pow]
            _ ≤ 𝔮⁻¹ ^ n * ‖(y : F) ^ n‖ₐ :=
              mul_le_mul_of_nonneg_left hcge (pow_nonneg hqi.le n)
        have hc : (y : F) ^ n ∉ kpUnitPowerSet F n := fun hc => by
          rw [residueAbs_of_mem_kpUnitPowerSet hc] at hcge
          have := one_lt_pow₀ hq hn
          linarith
        rw [ite_eq_left hc₁, ite_eq_left hc₂, Set.indicator_of_notMem hc, mul_inv, inv_pow,
          inv_inv]
        push_cast
        ring
      · -- elements of absolute value one
        have hy1 : ‖(y : F)‖ₐ = 1 := residueAbs_eq_one_of_inv_lt_of_lt h₁ h₂
        have hc : (y : F) ^ n ∈ kpUnitPowerSet F n := ⟨y, hy1, rfl⟩
        have hc1 : ‖(y : F) ^ n‖ₐ = 1 := residueAbs_of_mem_kpUnitPowerSet hc
        have hc₂ : ¬ 1 ≤ r * (𝔮⁻¹ ^ n * ‖(y : F) ^ n‖ₐ) := by
          rw [hc1, mul_one, not_le]
          calc r * 𝔮⁻¹ ^ n < 𝔮 ^ n * 𝔮⁻¹ ^ n := mul_lt_mul_of_pos_right hr₂ (pow_pos hqi n)
            _ = 1 := residueCard_pow_mul_inv_pow
        have hc₁ : 1 ≤ r * ‖(y : F) ^ n‖ₐ := by rw [hc1, mul_one]; exact hr₁
        rw [ite_eq_right hc₂, ite_eq_left hc₁, Set.indicator_of_mem hc, hc1,
          kpPowerValue_of_mem_kpUnitPowerSet hn hunr hc]
        push_cast
        ring

/-- For `r ≥ qⁿ` the shell function is homogeneous under multiplication by `ϖⁿ`, with a change of
radius. -/
theorem kpRootShell_kpUniformizerUnit_pow_mul (hn : n ≠ 0)
    (hunr : ∀ y : Fˣ, ‖(y : F)‖ₐ = 1 → χ y = 1) {r : ℝ} (hr : 𝔮 ^ n ≤ r) (u : F) :
    kpRootShell n χ r (((kpUniformizerUnit F : Fˣ) : F) ^ n * u) =
      (((𝔮 ^ n : ℝ) : ℂ) * ((χ (kpUniformizerUnit F) : ℂˣ) : ℂ)⁻¹) *
        kpRootShell n χ (𝔮⁻¹ ^ n * r) u := by
  have hχ := forall_pow_eq_one_of_unramified hn hunr
  have h₁ : 1 ≤ r := one_le_residueCard_pow.trans hr
  have h₂ : 1 ≤ 𝔮⁻¹ ^ n * r := by
    calc (1 : ℝ) = 𝔮⁻¹ ^ n * 𝔮 ^ n := by rw [mul_comm, residueCard_pow_mul_inv_pow]
      _ ≤ 𝔮⁻¹ ^ n * r := mul_le_mul_of_nonneg_left hr (pow_nonneg residueCard_inv_pos.le n)
  rw [kpRootShell_of_one_le h₁, kpRootShell_of_one_le h₂, kpPowerValue_pow_mul hχ,
    residueAbs_kpUniformizerUnit_pow_mul,
    show r * (𝔮⁻¹ ^ n * ‖u‖ₐ) = 𝔮⁻¹ ^ n * r * ‖u‖ₐ by ring]
  split_ifs
  · rw [mul_inv, inv_pow, inv_inv]
    push_cast
    ring
  · rw [mul_zero]

end Shell

/-! ### Regularized shell integrals -/

section ShellIntegrals

variable {n : ℕ} {χ : Fˣ →* ℂˣ}
variable [MeasurableSpace F] [BorelSpace F] (μ : Measure F) [μ.IsAddHaarMeasure]

theorem measurableSet_kpUnitPowerSet_inter (n : ℕ) (r : ℝ) :
    MeasurableSet (kpUnitPowerSet F n ∩ {u : F | ‖u - 1‖ₐ ≤ r}) :=
  (isClosed_kpUnitPowerSet n).measurableSet.inter
    (isClosed_residueAbs_comp_le (continuous_sub_right 1) r).measurableSet

omit [BorelSpace F] in
theorem measure_kpUnitPowerSet_ne_top (n : ℕ) : μ (kpUnitPowerSet F n) ≠ ∞ :=
  ne_top_of_le_ne_top (measure_residueAbsBall_ne_top μ 1)
    (measure_mono fun _ hu => (residueAbs_of_mem_kpUnitPowerSet hu).le)

/-- The regularized shell integral for `r < 1`: the measure of the `n`-th powers of units of
absolute value `1` in the ball `|u - 1| ≤ r`. -/
theorem kpRegularizedIntegral_kpRootShell_of_lt_one_of_unramified (hn : n ≠ 0)
    (hunr : ∀ y : Fˣ, ‖(y : F)‖ₐ = 1 → χ y = 1) (hX : χ (kpUniformizerUnit F) ≠ 1)
    {r : ℝ} (hr : r < 1) (hreg : IsKPRegularizable n (kpRootMultiplier n χ) (kpRootShell n χ r)) :
    kpRegularizedIntegral μ n (kpRootMultiplier n χ) (kpRootShell n χ r) =
      ((μ.real (kpUnitPowerSet F n ∩ {u : F | ‖u - 1‖ₐ ≤ r}) : ℝ) : ℂ) := by
  have he := kpRootShell_of_lt_one_of_unramified (χ := χ) hn hunr hr
  have hm := measurableSet_kpUnitPowerSet_inter (F := F) n r
  have hfin : μ (kpUnitPowerSet F n ∩ {u : F | ‖u - 1‖ₐ ≤ r}) ≠ ∞ :=
    ne_top_of_le_ne_top (measure_kpUnitPowerSet_ne_top μ n) (measure_mono Set.inter_subset_left)
  have hi : Integrable (kpRootShell n χ r) μ := by
    rw [he]
    exact (integrable_indicator_iff hm).mpr (integrableOn_const hfin)
  rw [kpRegularizedIntegral_eq_integral hreg hi ⟨_, kpScaleFactor_kpRootMultiplier_ne_zero hX⟩,
    he, integral_indicator_const _ hm, Complex.real_smul, mul_one]

/-- The regularized shell integral for `1 ≤ r < qⁿ`: `μ(W) / (1 - χ(ϖ))`, with `W` the `n`-th
powers of units of absolute value `1`. -/
theorem kpRegularizedIntegral_kpRootShell_of_unramified (hn : n ≠ 0)
    (hunr : ∀ y : Fˣ, ‖(y : F)‖ₐ = 1 → χ y = 1) (hX : χ (kpUniformizerUnit F) ≠ 1)
    {r : ℝ} (hr₁ : 1 ≤ r) (hr₂ : r < 𝔮 ^ n)
    (hreg : IsKPRegularizable n (kpRootMultiplier n χ) (kpRootShell n χ r)) :
    kpRegularizedIntegral μ n (kpRootMultiplier n χ) (kpRootShell n χ r) =
      ((μ.real (kpUnitPowerSet F n) : ℝ) : ℂ) / (1 - ((χ (kpUniformizerUnit F) : ℂˣ) : ℂ)) := by
  have hm : MeasurableSet (kpUnitPowerSet F n) := (isClosed_kpUnitPowerSet n).measurableSet
  rw [kpRegularizedIntegral_eq hreg (kpScaleFactor_kpRootMultiplier_ne_zero hX)]
  have hfun : kpScaleDifference n (kpRootMultiplier n χ) (kpUniformizerUnit F) (kpRootShell n χ r) =
      fun c => -(((𝔮 ^ n : ℝ) : ℂ) * ((χ (kpUniformizerUnit F) : ℂˣ) : ℂ)⁻¹) *
        (kpUnitPowerSet F n).indicator (fun _ => (1 : ℂ)) c :=
    funext (kpScaleDifference_kpRootShell_of_unramified hn hunr hr₁ hr₂)
  rw [hfun, integral_const_mul, integral_indicator_const _ hm, Complex.real_smul, mul_one,
    kpScaleFactor_kpRootMultiplier_kpUniformizerUnit]
  have hQ : ((𝔮 ^ n : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    exact (pow_pos residueCard_pos n).ne'
  have hX0 : ((χ (kpUniformizerUnit F) : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
  have hX1 : (1 : ℂ) - ((χ (kpUniformizerUnit F) : ℂˣ) : ℂ) ≠ 0 := by
    rw [sub_ne_zero, ne_comm]
    exact fun h => hX (Units.val_eq_one.mp h)
  have hX1' : (1 : ℂ) - ((χ (kpUniformizerUnit F) : ℂˣ) : ℂ)⁻¹ ≠ 0 := by
    rw [sub_ne_zero, ne_comm, inv_ne_one]
    exact fun h => hX (Units.val_eq_one.mp h)
  set X : ℂ := ((χ (kpUniformizerUnit F) : ℂˣ) : ℂ) with hXdef
  set Q : ℂ := ((𝔮 ^ n : ℝ) : ℂ) with hQdef
  set v : ℂ := ((μ.real (kpUnitPowerSet F n) : ℝ) : ℂ) with hvdef
  have h1X : (1 : ℂ) - X = -X * (1 - X⁻¹) := by
    rw [mul_sub, mul_one, neg_mul, mul_inv_cancel₀ hX0]
    ring
  rw [eq_div_iff hX1, h1X,
    show (Q * (1 - X⁻¹))⁻¹ * (-(Q * X⁻¹) * v) * (-X * (1 - X⁻¹)) =
      (Q * (1 - X⁻¹))⁻¹ * (Q * (1 - X⁻¹)) * (X⁻¹ * X) * v by ring,
    inv_mul_cancel₀ (mul_ne_zero hQ hX1'), inv_mul_cancel₀ hX0, one_mul, one_mul]

end ShellIntegrals

/-! ### The inner integral -/

section Inner

variable {n : ℕ} {χ : Fˣ →* ℂˣ}
variable [MeasurableSpace F] [BorelSpace F] (μ : Measure F) [μ.IsAddHaarMeasure]

/-- The inner integral for `0 < |s| < 1`. -/
theorem kpRootKernelInner_of_lt_one_of_unramified (hn : n ≠ 0)
    (hunr : ∀ y : Fˣ, ‖(y : F)‖ₐ = 1 → χ y = 1) (hX : χ (kpUniformizerUnit F) ≠ 1)
    (hreg : ∀ s, IsKPRegularizable n (kpRootMultiplier n χ) (fun t => kpRootKernel n χ 1 t s))
    {s : F} (hs : s ≠ 0) (hs₁ : ‖s‖ₐ < 1) :
    kpRootKernelInner n χ μ 1 s = (((‖s‖ₐ)⁻¹ : ℝ) : ℂ) *
      ((μ.real (kpUnitPowerSet F n ∩ {u : F | ‖u - 1‖ₐ ≤ ‖s‖ₐ}) : ℝ) : ℂ) := by
  obtain ⟨hsh, hG⟩ := kpRootKernelInner_eq_shell μ hn hs (hreg s)
  rw [hG, kpRegularizedIntegral_kpRootShell_of_lt_one_of_unramified μ hn hunr hX hs₁ hsh]

/-- The inner integral for `1 ≤ |s| < qⁿ`. -/
theorem kpRootKernelInner_of_unramified (hn : n ≠ 0)
    (hunr : ∀ y : Fˣ, ‖(y : F)‖ₐ = 1 → χ y = 1) (hX : χ (kpUniformizerUnit F) ≠ 1)
    (hreg : ∀ s, IsKPRegularizable n (kpRootMultiplier n χ) (fun t => kpRootKernel n χ 1 t s))
    {s : F} (hs₁ : 1 ≤ ‖s‖ₐ) (hs₂ : ‖s‖ₐ < 𝔮 ^ n) :
    kpRootKernelInner n χ μ 1 s = (((‖s‖ₐ)⁻¹ : ℝ) : ℂ) *
      (((μ.real (kpUnitPowerSet F n) : ℝ) : ℂ) / (1 - ((χ (kpUniformizerUnit F) : ℂˣ) : ℂ))) := by
  have hs : s ≠ 0 := by
    rintro rfl
    rw [map_zero] at hs₁
    exact absurd hs₁ (not_le.mpr one_pos)
  obtain ⟨hsh, hG⟩ := kpRootKernelInner_eq_shell μ hn hs (hreg s)
  rw [hG, kpRegularizedIntegral_kpRootShell_of_unramified μ hn hunr hX hs₁ hs₂ hsh]

/-- For `|s| ≥ qⁿ` the inner integral is homogeneous under multiplication by `ϖⁿ`. -/
theorem kpRootKernelInner_kpUniformizerUnit_pow_mul (hn : n ≠ 0)
    (hunr : ∀ y : Fˣ, ‖(y : F)‖ₐ = 1 → χ y = 1)
    (hreg : ∀ s, IsKPRegularizable n (kpRootMultiplier n χ) (fun t => kpRootKernel n χ 1 t s))
    {s : F} (hs : 𝔮 ^ n ≤ ‖s‖ₐ) :
    kpRootKernelInner n χ μ 1 (((kpUniformizerUnit F : Fˣ) : F) ^ n * s) =
      (((𝔮 ^ n : ℝ) : ℂ) * ((χ (kpUniformizerUnit F) : ℂˣ) : ℂ)) *
        kpRootKernelInner n χ μ 1 s := by
  set ϖ : F := ((kpUniformizerUnit F : Fˣ) : F) with hϖdef
  set X : ℂ := ((χ (kpUniformizerUnit F) : ℂˣ) : ℂ) with hXdef
  set Q : ℂ := ((𝔮 ^ n : ℝ) : ℂ) with hQdef
  have hϖ0 : ϖ ^ n ≠ 0 := pow_ne_zero _ (Units.ne_zero _)
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [map_zero] at hs
    exact absurd hs (not_le.mpr (pow_pos residueCard_pos n))
  have hs'0 : ϖ ^ n * s ≠ 0 := mul_ne_zero hϖ0 hs0
  have habs : ‖ϖ ^ n * s‖ₐ = 𝔮⁻¹ ^ n * ‖s‖ₐ := residueAbs_kpUniformizerUnit_pow_mul s
  obtain ⟨hsh, hGs⟩ := kpRootKernelInner_eq_shell μ hn hs0 (hreg s)
  obtain ⟨hsh', hGs'⟩ := kpRootKernelInner_eq_shell μ hn hs'0 (hreg _)
  rw [habs] at hsh' hGs'
  have hscale := kpRegularizedIntegral_comp_mul (μ := μ) hsh hϖ0
  have hfun : (fun c => kpRootShell n χ ‖s‖ₐ (ϖ ^ n * c)) =
      fun c => (Q * X⁻¹) * kpRootShell n χ (𝔮⁻¹ ^ n * ‖s‖ₐ) c :=
    funext fun c => kpRootShell_kpUniformizerUnit_pow_mul hn hunr hs c
  have hinv : ((𝔮⁻¹ ^ n)⁻¹ : ℝ) = 𝔮 ^ n := by rw [inv_pow, inv_inv]
  rw [hfun, kpRegularizedIntegral_const_mul hsh', map_pow, residueAbs_kpUniformizerUnit, hinv,
    ← hQdef] at hscale
  set L := kpRegularizedIntegral μ n (kpRootMultiplier n χ) (kpRootShell n χ ‖s‖ₐ) with hLdef
  set L' := kpRegularizedIntegral μ n (kpRootMultiplier n χ) (kpRootShell n χ (𝔮⁻¹ ^ n * ‖s‖ₐ))
    with hL'def
  have hQ : Q ≠ 0 := by
    rw [hQdef, Complex.ofReal_ne_zero]
    exact (pow_pos residueCard_pos n).ne'
  have hX0 : X ≠ 0 := Units.ne_zero _
  have hL' : L' = X * L := by
    have h₂ : Q * X⁻¹ * L' = Q * X⁻¹ * (X * L) := by
      rw [hscale, show Q * X⁻¹ * (X * L) = Q * (X⁻¹ * X) * L by ring, inv_mul_cancel₀ hX0,
        mul_one]
    exact mul_left_cancel₀ (mul_ne_zero hQ (inv_ne_zero hX0)) h₂
  rw [hGs', hGs, hL', mul_inv, inv_pow, inv_inv, Complex.ofReal_mul]
  ring

end Inner

/-! ### Shells of the absolute value -/

section Spheres

variable [MeasurableSpace F] [BorelSpace F] (μ : Measure F) [μ.IsAddHaarMeasure]

theorem measurableSet_residueAbs_eq (R : ℝ) : MeasurableSet {x : F | ‖x‖ₐ = R} :=
  (isClosed_eq continuous_residueAbs continuous_const).measurableSet

/-- The sphere of radius `|d|` has measure `|d|` times that of the units of absolute value `1`. -/
theorem measureReal_residueAbs_eq {d : F} (hd : d ≠ 0) :
    μ.real {x : F | ‖x‖ₐ = ‖d‖ₐ} = ‖d‖ₐ * μ.real {x : F | ‖x‖ₐ = 1} := by
  have hd' : 0 < ‖d‖ₐ := (AbsoluteValue.pos_iff _).mpr hd
  have hset : {x : F | ‖x‖ₐ = ‖d‖ₐ} = (fun x => d⁻¹ * x) ⁻¹' {x : F | ‖x‖ₐ = 1} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, map_mul, map_inv₀]
    rw [inv_mul_eq_one₀ hd'.ne', eq_comm]
  rw [hset, measureReal_def, measure_preimage_mul_left μ (inv_ne_zero hd)
    (measurableSet_residueAbs_eq 1), ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    map_inv₀, inv_inv, measureReal_def]

omit [BorelSpace F] in
theorem measure_residueAbs_eq_ne_top (R : ℝ) : μ {x : F | ‖x‖ₐ = R} ≠ ∞ :=
  ne_top_of_le_ne_top (measure_residueAbsBall_ne_top μ R)
    (measure_mono fun x (hx : ‖x‖ₐ = R) => show ‖x‖ₐ ≤ R from hx.le)

/-- `∫ (∑_{m < n} q^{-m} 1[|s| = q^m]) = n μ{|x| = 1}`. -/
theorem integral_sum_indicator_residueAbs_eq (n : ℕ) :
    ∫ s, (∑ m ∈ Finset.range n,
      {x : F | ‖x‖ₐ = 𝔮 ^ m}.indicator (fun _ => ((𝔮⁻¹ ^ m : ℝ) : ℂ)) s) ∂μ =
      ((n * μ.real {x : F | ‖x‖ₐ = 1} : ℝ) : ℂ) := by
  rw [integral_finsetSum _ fun m _ =>
    (integrable_indicator_iff (measurableSet_residueAbs_eq _)).mpr
      (integrableOn_const (measure_residueAbs_eq_ne_top μ _))]
  have hterm : ∀ m : ℕ, ∫ s, {x : F | ‖x‖ₐ = 𝔮 ^ m}.indicator
      (fun _ => ((𝔮⁻¹ ^ m : ℝ) : ℂ)) s ∂μ = ((μ.real {x : F | ‖x‖ₐ = 1} : ℝ) : ℂ) := by
    intro m
    have hd : ((LocalField.uniformizer F)⁻¹) ^ m ≠ 0 :=
      pow_ne_zero _ (inv_ne_zero (LocalField.uniformizer_ne_zero F))
    have habs : ‖((LocalField.uniformizer F)⁻¹) ^ m‖ₐ = 𝔮 ^ m := by
      rw [map_pow, map_inv₀, residueAbs_uniformizer, inv_inv]
    rw [integral_indicator_const _ (measurableSet_residueAbs_eq _), ← habs,
      measureReal_residueAbs_eq μ hd, habs, Complex.real_smul, ← Complex.ofReal_mul,
      mul_comm (𝔮 ^ m), mul_assoc, ← mul_pow, mul_inv_cancel₀ residueCard_pos.ne', one_pow,
      mul_one]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

end Spheres

/-! ### Discreteness of the absolute value: spheres -/

section SphereSums

/-- The weighted indicator `∑_{m < n} q^{-m} 1[|s| = q^m]` equals `|s|⁻¹` on `1 ≤ |s| < qⁿ` and
vanishes elsewhere. -/
theorem sum_indicator_residueAbs_eq (n : ℕ) (s : F) :
    ∑ m ∈ Finset.range n, {x : F | ‖x‖ₐ = 𝔮 ^ m}.indicator (fun _ => ((𝔮⁻¹ ^ m : ℝ) : ℂ)) s =
      if 1 ≤ ‖s‖ₐ ∧ ‖s‖ₐ < 𝔮 ^ n then (((‖s‖ₐ)⁻¹ : ℝ) : ℂ) else 0 := by
  have hq := one_lt_residueCard (F := F)
  split_ifs with h
  · obtain ⟨h₁, h₂⟩ := h
    have hs : s ≠ 0 := by
      rintro rfl
      rw [map_zero] at h₁
      exact absurd h₁ (not_le.mpr one_pos)
    have hsi : ‖s⁻¹‖ₐ ≤ 1 := by
      rw [map_inv₀]
      exact inv_le_one_of_one_le₀ h₁
    obtain ⟨m, hm⟩ := exists_residueAbs_eq_inv_pow (inv_ne_zero hs) hsi
    have hsm : ‖s‖ₐ = 𝔮 ^ m := by
      rw [map_inv₀, inv_pow] at hm
      exact inv_injective hm
    have hmn : m < n := by
      rw [hsm] at h₂
      exact (pow_lt_pow_iff_right₀ hq).mp h₂
    rw [Finset.sum_eq_single m]
    · rw [Set.indicator_of_mem (show s ∈ {x : F | ‖x‖ₐ = 𝔮 ^ m} from hsm), hsm, inv_pow]
    · intro m' _ hm'
      apply Set.indicator_of_notMem
      intro (h' : ‖s‖ₐ = 𝔮 ^ m')
      rw [hsm] at h'
      exact hm' (pow_right_injective₀ residueCard_pos hq.ne' h').symm
    · intro hm'
      exact absurd (Finset.mem_range.mpr hmn) hm'
  · apply Finset.sum_eq_zero
    intro m hm
    apply Set.indicator_of_notMem
    intro (h' : ‖s‖ₐ = 𝔮 ^ m)
    apply h
    rw [h']
    exact ⟨one_le_pow₀ hq.le, pow_lt_pow_right₀ hq (Finset.mem_range.mp hm)⟩

/-- The ball `|s| ≤ q⁻¹` is the union of `0` and the spheres `|s| = q^{-(i+1)}`. -/
theorem residueAbsBall_inv_eq_insert :
    {s : F | ‖s‖ₐ ≤ 𝔮⁻¹} = insert 0 (⋃ i : ℕ, {s : F | ‖s‖ₐ = 𝔮⁻¹ ^ (i + 1)}) := by
  ext s
  simp only [Set.mem_insert_iff, Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · intro hs
    by_cases h0 : s = 0
    · exact Or.inl h0
    · right
      obtain ⟨m, hm⟩ := exists_residueAbs_eq_inv_pow h0 (hs.trans residueCard_inv_lt_one.le)
      cases m with
      | zero =>
        rw [pow_zero] at hm
        rw [hm] at hs
        exact absurd hs (not_le.mpr residueCard_inv_lt_one)
      | succ i => exact ⟨i, hm⟩
  · rintro (rfl | ⟨i, hi⟩)
    · rw [map_zero]
      exact residueCard_inv_pos.le
    · rw [hi, pow_succ]
      exact mul_le_of_le_one_left residueCard_inv_pos.le
        (pow_le_one₀ residueCard_inv_pos.le residueCard_inv_lt_one.le)

end SphereSums

/-! ### The unramified constant -/

section Constant

variable {n : ℕ} {χ : Fˣ →* ℂˣ}
variable [MeasurableSpace F] [BorelSpace F] (μ : Measure F) [μ.IsAddHaarMeasure]

/-- The scale difference at the uniformizer of the inner integral: with `g` the restriction of the
inner integral to the ball `|s| ≤ q⁻¹`, it equals `g(ϖⁿ s) - qⁿ X g(s)` plus a multiple of
`∑_{m < n} q^{-m} 1[|s| = q^m]`, where `X = χ(ϖ)`. -/
theorem kpScaleDifference_kpRootKernelInner_of_unramified (hn : n ≠ 0)
    (hunr : ∀ y : Fˣ, ‖(y : F)‖ₐ = 1 → χ y = 1) (hX : χ (kpUniformizerUnit F) ≠ 1)
    (hreg : ∀ s, IsKPRegularizable n (kpRootMultiplier n χ) (fun t => kpRootKernel n χ 1 t s))
    (s : F) :
    kpScaleDifference n (kpRootMultiplier n χ⁻¹) (kpUniformizerUnit F)
        (kpRootKernelInner n χ μ 1) s =
      {s : F | ‖s‖ₐ ≤ 𝔮⁻¹}.indicator (kpRootKernelInner n χ μ 1)
          (((kpUniformizerUnit F : Fˣ) : F) ^ n * s) -
        ((𝔮 ^ n : ℝ) : ℂ) * ((χ (kpUniformizerUnit F) : ℂˣ) : ℂ) *
          {s : F | ‖s‖ₐ ≤ 𝔮⁻¹}.indicator (kpRootKernelInner n χ μ 1) s +
        -(((𝔮 ^ n : ℝ) : ℂ) * ((χ (kpUniformizerUnit F) : ℂˣ) : ℂ) *
            (((μ.real (kpUnitPowerSet F n) : ℝ) : ℂ) /
              (1 - ((χ (kpUniformizerUnit F) : ℂˣ) : ℂ)))) *
          ∑ m ∈ Finset.range n,
            {x : F | ‖x‖ₐ = 𝔮 ^ m}.indicator (fun _ => ((𝔮⁻¹ ^ m : ℝ) : ℂ)) s := by
  have hqi := residueCard_inv_pos (F := F)
  have habs := residueAbs_kpUniformizerUnit_pow_mul (n := n) s
  have hle : ‖((kpUniformizerUnit F : Fˣ) : F) ^ n * s‖ₐ ≤ ‖s‖ₐ := by
    rw [habs]
    exact mul_le_of_le_one_left (AbsoluteValue.nonneg _ _) residueCard_inv_pow_le_one
  unfold kpScaleDifference
  rw [kpRootMultiplier_inv_kpUniformizerUnit, sum_indicator_residueAbs_eq]
  by_cases hA : ‖s‖ₐ ≤ 𝔮⁻¹
  · have hs₁ : ¬ (1 ≤ ‖s‖ₐ ∧ ‖s‖ₐ < 𝔮 ^ n) := fun h =>
      absurd (h.1.trans hA) (not_le.mpr residueCard_inv_lt_one)
    rw [Set.indicator_of_mem (show ((kpUniformizerUnit F : Fˣ) : F) ^ n * s ∈
        {s : F | ‖s‖ₐ ≤ 𝔮⁻¹} from hle.trans hA),
      Set.indicator_of_mem (show s ∈ {s : F | ‖s‖ₐ ≤ 𝔮⁻¹} from hA), ite_eq_right hs₁, mul_zero,
      add_zero]
  · have hs1 : 1 ≤ ‖s‖ₐ := by
      by_contra h
      exact hA (residueAbs_le_inv_of_lt_one (not_le.mp h))
    rw [Set.indicator_of_notMem (show s ∉ {s : F | ‖s‖ₐ ≤ 𝔮⁻¹} from hA), mul_zero, sub_zero]
    by_cases hC : 𝔮 ^ n ≤ ‖s‖ₐ
    · have hs₁ : ¬ (1 ≤ ‖s‖ₐ ∧ ‖s‖ₐ < 𝔮 ^ n) := fun h => absurd hC (not_le.mpr h.2)
      have hout : ((kpUniformizerUnit F : Fˣ) : F) ^ n * s ∉ {s : F | ‖s‖ₐ ≤ 𝔮⁻¹} := by
        intro h
        have h' : ‖((kpUniformizerUnit F : Fˣ) : F) ^ n * s‖ₐ ≤ 𝔮⁻¹ := h
        rw [habs] at h'
        have h₁ : 1 ≤ 𝔮⁻¹ ^ n * ‖s‖ₐ := by
          calc (1 : ℝ) = 𝔮⁻¹ ^ n * 𝔮 ^ n := by rw [mul_comm, residueCard_pow_mul_inv_pow]
            _ ≤ 𝔮⁻¹ ^ n * ‖s‖ₐ := mul_le_mul_of_nonneg_left hC (pow_nonneg hqi.le n)
        linarith [residueCard_inv_lt_one (F := F)]
      rw [Set.indicator_of_notMem hout, ite_eq_right hs₁, mul_zero, add_zero,
        kpRootKernelInner_kpUniformizerUnit_pow_mul μ hn hunr hreg hC, sub_self]
    · have hs₂ : ‖s‖ₐ < 𝔮 ^ n := not_le.mp hC
      have hin : ((kpUniformizerUnit F : Fˣ) : F) ^ n * s ∈ {s : F | ‖s‖ₐ ≤ 𝔮⁻¹} := by
        show ‖((kpUniformizerUnit F : Fˣ) : F) ^ n * s‖ₐ ≤ 𝔮⁻¹
        apply residueAbs_le_inv_of_lt_one
        rw [habs]
        calc 𝔮⁻¹ ^ n * ‖s‖ₐ < 𝔮⁻¹ ^ n * 𝔮 ^ n := mul_lt_mul_of_pos_left hs₂ (pow_pos hqi n)
          _ = 1 := by rw [mul_comm, residueCard_pow_mul_inv_pow]
      rw [Set.indicator_of_mem hin, ite_eq_left ⟨hs1, hs₂⟩,
        kpRootKernelInner_of_unramified μ hn hunr hX hreg hs1 hs₂]
      ring

/-- The integral of the inner integral over the ball `|s| ≤ q⁻¹`: the sphere `|s| = q^{-(i+1)}`
contributes `μ(W ∩ {|u - 1| ≤ q^{-(i+1)}}) μ₁`, and these sum to `n μ(W) q / (q - 1)² · μ₁`. -/
theorem integral_indicator_kpRootKernelInner_of_unramified (hn : n ≠ 0) {ζ : F}
    (hζ : IsPrimitiveRoot ζ n) (hunr : ∀ y : Fˣ, ‖(y : F)‖ₐ = 1 → χ y = 1)
    (hX : χ (kpUniformizerUnit F) ≠ 1)
    (hreg : ∀ s, IsKPRegularizable n (kpRootMultiplier n χ) (fun t => kpRootKernel n χ 1 t s))
    (hG : IsKPRegularizable n (kpRootMultiplier n χ⁻¹) (kpRootKernelInner n χ μ 1)) :
    ∫ s, {s : F | ‖s‖ₐ ≤ 𝔮⁻¹}.indicator (kpRootKernelInner n χ μ 1) s ∂μ =
      ((n * μ.real (kpUnitPowerSet F n) * 𝔮 / (𝔮 - 1) ^ 2 * μ.real {x : F | ‖x‖ₐ = 1} : ℝ) :
        ℂ) := by
  have := Langlands.LocalField.nhdsNE_zero_neBot F
  have hqi := residueCard_inv_pos (F := F)
  have hshell : ∀ i : ℕ, ∫ s in {s : F | ‖s‖ₐ = 𝔮⁻¹ ^ (i + 1)}, kpRootKernelInner n χ μ 1 s ∂μ =
      ((μ.real (kpUnitPowerSet F n ∩ {u : F | ‖u - 1‖ₐ ≤ 𝔮⁻¹ ^ (i + 1)}) *
        μ.real {x : F | ‖x‖ₐ = 1} : ℝ) : ℂ) := by
    intro i
    have hd : (LocalField.uniformizer F) ^ (i + 1) ≠ 0 :=
      pow_ne_zero _ (LocalField.uniformizer_ne_zero F)
    have hdabs : ‖(LocalField.uniformizer F) ^ (i + 1)‖ₐ = 𝔮⁻¹ ^ (i + 1) := by
      rw [map_pow, residueAbs_uniformizer]
    have hpos : 0 < 𝔮⁻¹ ^ (i + 1) := pow_pos hqi _
    have hlt : 𝔮⁻¹ ^ (i + 1) < 1 :=
      pow_lt_one₀ hqi.le residueCard_inv_lt_one (Nat.succ_ne_zero i)
    have hmeas : μ.real {s : F | ‖s‖ₐ = 𝔮⁻¹ ^ (i + 1)} =
        𝔮⁻¹ ^ (i + 1) * μ.real {x : F | ‖x‖ₐ = 1} := by
      rw [← hdabs]
      exact measureReal_residueAbs_eq μ hd
    rw [setIntegral_congr_fun (measurableSet_residueAbs_eq _) (g := fun _ =>
      ((((𝔮⁻¹ ^ (i + 1))⁻¹ : ℝ) : ℂ) * ((μ.real (kpUnitPowerSet F n ∩
        {u : F | ‖u - 1‖ₐ ≤ 𝔮⁻¹ ^ (i + 1)}) : ℝ) : ℂ)))]
    · rw [setIntegral_const, hmeas, Complex.real_smul, ← Complex.ofReal_mul,
        ← Complex.ofReal_mul]
      congr 1
      generalize μ.real (kpUnitPowerSet F n ∩ {u : F | ‖u - 1‖ₐ ≤ 𝔮⁻¹ ^ (i + 1)}) = m
      generalize μ.real {x : F | ‖x‖ₐ = 1} = v
      rw [show 𝔮⁻¹ ^ (i + 1) * v * ((𝔮⁻¹ ^ (i + 1))⁻¹ * m) =
          m * v * (𝔮⁻¹ ^ (i + 1) * (𝔮⁻¹ ^ (i + 1))⁻¹) by ring,
        mul_inv_cancel₀ hpos.ne', mul_one]
    · intro s hs
      have hs' : ‖s‖ₐ = 𝔮⁻¹ ^ (i + 1) := hs
      have hs0 : s ≠ 0 := by
        rintro rfl
        rw [map_zero] at hs'
        exact hpos.ne hs'
      rw [kpRootKernelInner_of_lt_one_of_unramified μ hn hunr hX hreg hs0 (by rw [hs']; exact hlt),
        hs']
  have hdisj : Pairwise (Function.onFun Disjoint fun i : ℕ =>
      {s : F | ‖s‖ₐ = 𝔮⁻¹ ^ (i + 1)}) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro s hi hj
    have hi' : ‖s‖ₐ = 𝔮⁻¹ ^ (i + 1) := hi
    have hj' : ‖s‖ₐ = 𝔮⁻¹ ^ (j + 1) := hj
    rw [hi'] at hj'
    exact hij (Nat.add_right_cancel (pow_right_injective₀ hqi residueCard_inv_lt_one.ne hj'))
  have hunion : (⋃ i : ℕ, {s : F | ‖s‖ₐ = 𝔮⁻¹ ^ (i + 1)}) ⊆ {s : F | ‖s‖ₐ ≤ 𝔮⁻¹} := by
    intro s hs
    rw [residueAbsBall_inv_eq_insert]
    exact Set.mem_insert_of_mem _ hs
  have hGB : IntegrableOn (kpRootKernelInner n χ μ 1) {s : F | ‖s‖ₐ ≤ 𝔮⁻¹} μ :=
    hG.continuous.continuousOn.integrableOn_compact' (isCompact_residueAbsBall _)
      (measurableSet_residueAbsBall _)
  have hsum := hasSum_integral_iUnion (μ := μ) (f := kpRootKernelInner n χ μ 1)
    (fun i => measurableSet_residueAbs_eq (𝔮⁻¹ ^ (i + 1))) hdisj (hGB.mono_set hunion)
  have hBae : {s : F | ‖s‖ₐ ≤ 𝔮⁻¹} =ᵐ[μ] ⋃ i : ℕ, {s : F | ‖s‖ₐ = 𝔮⁻¹ ^ (i + 1)} := by
    rw [residueAbsBall_inv_eq_insert]
    exact insert_ae_eq_self 0 _
  rw [← setIntegral_congr_set hBae, ← integral_indicator (measurableSet_residueAbsBall _)] at hsum
  simp_rw [hshell] at hsum
  exact hsum.unique (Complex.hasSum_ofReal.mpr
    ((hasSum_measureReal_kpUnitPowerSet_inter μ hn hζ).mul_right _))

/-- **The unramified case.** Suppose that `F` contains a primitive `n`-th root of unity and that
the inner and outer regularizability hypotheses `hreg` and `hG` hold. For an unramified character
`χ` with `χ(ϖ) ≠ 1`, the double regularized integral of the kernel at radius `1` is
`μ₁ n μ(W) (q - X)(1 - qX) / ((q - 1)² (1 - X)²)`, where `X = χ(ϖ)`, `μ₁` is the measure of the
units of absolute value `1` and `W` the set of their `n`-th powers. -/
theorem kpRootKernelConstant_of_unramified (hn : n ≠ 0) {ζ : F} (hζ : IsPrimitiveRoot ζ n)
    (hunr : ∀ y : Fˣ, ‖(y : F)‖ₐ = 1 → χ y = 1) (hX : χ (kpUniformizerUnit F) ≠ 1)
    (hreg : ∀ s, IsKPRegularizable n (kpRootMultiplier n χ) (fun t => kpRootKernel n χ 1 t s))
    (hG : IsKPRegularizable n (kpRootMultiplier n χ⁻¹) (kpRootKernelInner n χ μ 1)) :
    kpRootKernelConstant n χ μ 1 =
      ((μ.real {x : F | ‖x‖ₐ = 1} * n * μ.real (kpUnitPowerSet F n) : ℝ) : ℂ) *
        (((𝔮 : ℂ) - ((χ (kpUniformizerUnit F) : ℂˣ) : ℂ)) *
          (1 - (𝔮 : ℂ) * ((χ (kpUniformizerUnit F) : ℂˣ) : ℂ))) /
        (((𝔮 : ℂ) - 1) ^ 2 * (1 - ((χ (kpUniformizerUnit F) : ℂˣ) : ℂ)) ^ 2) := by
  have hq := one_lt_residueCard (F := F)
  have hϖ0 : ((kpUniformizerUnit F : Fˣ) : F) ^ n ≠ 0 := pow_ne_zero _ (Units.ne_zero _)
  have hQ : ((𝔮 ^ n : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    exact (pow_pos residueCard_pos n).ne'
  have hX0 : ((χ (kpUniformizerUnit F) : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
  have hX1 : (1 : ℂ) - ((χ (kpUniformizerUnit F) : ℂˣ) : ℂ) ≠ 0 := by
    rw [sub_ne_zero, ne_comm]
    exact fun h => hX (Units.val_eq_one.mp h)
  have hgin : Integrable ({s : F | ‖s‖ₐ ≤ 𝔮⁻¹}.indicator (kpRootKernelInner n χ μ 1)) μ :=
    integrable_indicator_residueAbsBall μ hG.continuous _
  have hgin' : Integrable (fun s => {s : F | ‖s‖ₐ ≤ 𝔮⁻¹}.indicator (kpRootKernelInner n χ μ 1)
      (((kpUniformizerUnit F : Fˣ) : F) ^ n * s)) μ :=
    integrable_comp_mul_left μ hgin hϖ0
  have he : Integrable (fun s => ∑ m ∈ Finset.range n,
      {x : F | ‖x‖ₐ = 𝔮 ^ m}.indicator (fun _ => ((𝔮⁻¹ ^ m : ℝ) : ℂ)) s) μ :=
    integrable_finsetSum _ fun m _ =>
      (integrable_indicator_iff (measurableSet_residueAbs_eq _)).mpr
        (integrableOn_const (measure_residueAbs_eq_ne_top μ _))
  have hI1 : ∫ s, {s : F | ‖s‖ₐ ≤ 𝔮⁻¹}.indicator (kpRootKernelInner n χ μ 1)
      (((kpUniformizerUnit F : Fˣ) : F) ^ n * s) ∂μ =
      ((𝔮 ^ n : ℝ) : ℂ) * ∫ s, {s : F | ‖s‖ₐ ≤ 𝔮⁻¹}.indicator (kpRootKernelInner n χ μ 1) s ∂μ := by
    rw [integral_comp_mul_left_abs μ _ hϖ0, map_pow, residueAbs_kpUniformizerUnit, inv_pow,
      inv_inv]
  have hfac : kpScaleFactor n (kpRootMultiplier n χ⁻¹) (kpUniformizerUnit F) ≠ 0 := by
    rw [kpScaleFactor_kpRootMultiplier_inv_kpUniformizerUnit]
    exact mul_ne_zero hQ hX1
  unfold kpRootKernelConstant
  rw [kpRegularizedIntegral_eq hG hfac,
    integral_congr_ae (Filter.Eventually.of_forall
      (kpScaleDifference_kpRootKernelInner_of_unramified μ hn hunr hX hreg)),
    integral_add, integral_sub hgin' (hgin.const_mul _), integral_const_mul, integral_const_mul,
    hI1, integral_indicator_kpRootKernelInner_of_unramified μ hn hζ hunr hX hreg hG,
    integral_sum_indicator_residueAbs_eq μ n, kpScaleFactor_kpRootMultiplier_inv_kpUniformizerUnit]
  · have hq0 : ((LocalField.residueCardinality F : ℕ) : ℂ) ≠ 0 := by
      exact_mod_cast residueCard_pos.ne'
    have hq1 : ((LocalField.residueCardinality F : ℕ) : ℂ) - 1 ≠ 0 := by
      rw [sub_ne_zero]
      exact_mod_cast hq.ne'
    push_cast
    field_simp
    ring
  · exact hgin'.sub (hgin.const_mul _)
  · exact he.const_mul _

/-- In the unramified case, if `n ≠ 0` in `F`, `F` contains a primitive `n`-th root of unity, and
the inner and outer regularizability hypotheses `hreg` and `hG` hold, the constant is nonzero as
soon as `χ(ϖ) ∉ {1, q, q⁻¹}`. -/
theorem kpRootKernelConstant_ne_zero_of_unramified (hn : (n : F) ≠ 0) {ζ : F}
    (hζ : IsPrimitiveRoot ζ n) (hunr : ∀ y : Fˣ, ‖(y : F)‖ₐ = 1 → χ y = 1)
    (hX : χ (kpUniformizerUnit F) ≠ 1)
    (hXq : ((χ (kpUniformizerUnit F) : ℂˣ) : ℂ) ≠ (𝔮 : ℂ))
    (hXq' : ((χ (kpUniformizerUnit F) : ℂˣ) : ℂ) ≠ (𝔮 : ℂ)⁻¹)
    (hreg : ∀ s, IsKPRegularizable n (kpRootMultiplier n χ) (fun t => kpRootKernel n χ 1 t s))
    (hG : IsKPRegularizable n (kpRootMultiplier n χ⁻¹) (kpRootKernelInner n χ μ 1)) :
    kpRootKernelConstant n χ μ 1 ≠ 0 := by
  have hn0 : n ≠ 0 := fun h => hn (by rw [h, Nat.cast_zero])
  rw [kpRootKernelConstant_of_unramified μ hn0 hζ hunr hX hreg hG]
  have hq := one_lt_residueCard (F := F)
  have hμ₁ : 0 < μ.real {x : F | ‖x‖ₐ = 1} := by
    rw [measureReal_residueAbs_eq_one]
    exact mul_pos (sub_pos.mpr residueCard_inv_lt_one) (measureReal_residueAbsBall_one_pos μ)
  have hv₀ := measureReal_kpUnitPowerSet_pos μ hn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
  have hX1 : (1 : ℂ) - ((χ (kpUniformizerUnit F) : ℂˣ) : ℂ) ≠ 0 := by
    rw [sub_ne_zero, ne_comm]
    exact fun h => hX (Units.val_eq_one.mp h)
  have hq1 : (𝔮 : ℂ) - 1 ≠ 0 := by
    rw [sub_ne_zero]
    exact_mod_cast hq.ne'
  have h₁ : (𝔮 : ℂ) - ((χ (kpUniformizerUnit F) : ℂˣ) : ℂ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hXq)
  have h₂ : (1 : ℂ) - (𝔮 : ℂ) * ((χ (kpUniformizerUnit F) : ℂˣ) : ℂ) ≠ 0 := by
    intro h
    apply hXq'
    apply eq_inv_of_mul_eq_one_left
    rw [mul_comm]
    exact (sub_eq_zero.mp h).symm
  refine div_ne_zero (mul_ne_zero ?_ (mul_ne_zero h₁ h₂))
    (mul_ne_zero (pow_ne_zero _ hq1) (pow_ne_zero _ hX1))
  rw [Complex.ofReal_ne_zero]
  exact (mul_pos (mul_pos hμ₁ hn') hv₀).ne'

end Constant

end Langlands.KazhdanPatterson

end
