import Langlands.Covering.KazhdanPatterson.KPRootKernelReduction
import Langlands.Covering.KazhdanPatterson.KPSimpleCongruence

/-! # The measure of `n`-th powers of units near `1` -/

noncomputable section

open MeasureTheory
open scoped NNReal ENNReal Topology

namespace Langlands.KazhdanPatterson

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

local notation "‖" x "‖ₐ" => LocalField.residueNormalizedAbsoluteValue F x
local notation "𝔮" => (LocalField.residueCardinality F : ℝ)

/-! ### Discreteness of the absolute value -/

section Discrete

theorem one_lt_residueCard : (1 : ℝ) < 𝔮 := by
  exact_mod_cast LocalField.residueCardinality_gt_one F

theorem residueCard_pos : (0 : ℝ) < 𝔮 := one_pos.trans one_lt_residueCard

theorem residueCard_inv_pos : (0 : ℝ) < 𝔮⁻¹ := inv_pos.mpr residueCard_pos

theorem residueCard_inv_lt_one : 𝔮⁻¹ < 1 := inv_lt_one_of_one_lt₀ one_lt_residueCard

theorem residueAbs_uniformizer : ‖LocalField.uniformizer F‖ₐ = 𝔮⁻¹ := by
  rw [LocalField.residueNormalizedAbsoluteValue_uniformizer, zpow_neg_one]

/-- Nonzero absolute values are integral powers of the residue cardinality `q`. -/
theorem exists_residueAbs_eq_zpow {x : F} (hx : x ≠ 0) : ∃ k : ℤ, ‖x‖ₐ = 𝔮 ^ k :=
  ⟨_, LocalField.residueNormalizedAbsoluteValue_of_ne_zero F hx⟩

theorem exists_residueAbs_eq_inv_pow {x : F} (hx : x ≠ 0) (h : ‖x‖ₐ ≤ 1) :
    ∃ m : ℕ, ‖x‖ₐ = 𝔮⁻¹ ^ m := by
  obtain ⟨k, hk⟩ := exists_residueAbs_eq_zpow hx
  have hq := one_lt_residueCard (F := F)
  have hk0 : k ≤ 0 := by
    by_contra h'
    have : (1 : ℝ) < 𝔮 ^ k := one_lt_zpow₀ hq (by omega)
    linarith
  refine ⟨(-k).toNat, ?_⟩
  rw [hk, inv_pow, ← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_neg, inv_inv]

/-- An absolute value smaller than `1` is at most `q⁻¹`. -/
theorem residueAbs_le_inv_of_lt_one {x : F} (h : ‖x‖ₐ < 1) : ‖x‖ₐ ≤ 𝔮⁻¹ := by
  by_cases hx : x = 0
  · rw [hx, map_zero]
    exact residueCard_inv_pos.le
  obtain ⟨m, hm⟩ := exists_residueAbs_eq_inv_pow hx h.le
  rw [hm] at h ⊢
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [pow_zero] at h
    exact lt_irrefl _ h
  calc 𝔮⁻¹ ^ m ≤ 𝔮⁻¹ ^ 1 :=
        pow_le_pow_of_le_one residueCard_inv_pos.le residueCard_inv_lt_one.le
          (Nat.one_le_iff_ne_zero.mpr hm0)
    _ = 𝔮⁻¹ := pow_one _

/-- An absolute value strictly between `q⁻¹` and `q` equals `1`. -/
theorem residueAbs_eq_one_of_inv_lt_of_lt {x : F} (h₁ : 𝔮⁻¹ < ‖x‖ₐ) (h₂ : ‖x‖ₐ < 𝔮) :
    ‖x‖ₐ = 1 := by
  have hx : x ≠ 0 := by
    rintro rfl
    rw [map_zero] at h₁
    linarith [residueCard_inv_pos (F := F)]
  obtain ⟨k, hk⟩ := exists_residueAbs_eq_zpow hx
  have hq := one_lt_residueCard (F := F)
  rw [hk] at h₁ h₂ ⊢
  rw [← zpow_neg_one] at h₁
  have a := (zpow_lt_zpow_iff_right₀ hq).mp h₁
  have b := (zpow_lt_zpow_iff_right₀ hq).mp (show 𝔮 ^ k < 𝔮 ^ (1 : ℤ) by rwa [zpow_one])
  have hk0 : k = 0 := by omega
  rw [hk0, zpow_zero]

/-- Roots of unity have absolute value `1`. -/
theorem residueAbs_eq_one_of_pow_eq_one {n : ℕ} (hn : n ≠ 0) {z : F} (hz : z ^ n = 1) :
    ‖z‖ₐ = 1 := by
  have h := congrArg (fun x => ‖x‖ₐ) hz
  simp only [map_pow, map_one] at h
  exact (pow_eq_one_iff_of_nonneg (AbsoluteValue.nonneg _ z) hn).mp h

end Discrete

/-! ### Subgroups of units -/

section Subgroups

variable (F)

/-- The units of absolute value `1`. -/
def kpAbsOneUnits : Subgroup Fˣ where
  carrier := {y | ‖(y : F)‖ₐ = 1}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, Units.val_mul, map_mul] at ha hb ⊢
    rw [ha, hb, one_mul]
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq, Units.val_inv_eq_inv_val, map_inv₀] at ha ⊢
    rw [ha, inv_one]

/-- The units of absolute value `1` at distance at most `q^{-k}` from `1`. -/
def kpPrincipalUnits (k : ℕ) : Subgroup Fˣ where
  carrier := {y | ‖(y : F)‖ₐ = 1 ∧ ‖(y : F) - 1‖ₐ ≤ 𝔮⁻¹ ^ k}
  one_mem' := by
    refine ⟨by simp, ?_⟩
    simp only [Units.val_one, sub_self, map_zero]
    exact pow_nonneg residueCard_inv_pos.le k
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨by rw [Units.val_mul, map_mul, ha, hb, one_mul], ?_⟩
    rw [Units.val_mul, show (a : F) * b - 1 = a * ((b : F) - 1) + ((a : F) - 1) by ring]
    refine (LocalField.residueNormalizedAbsoluteValue_add_le_max F _ _).trans (max_le ?_ ha')
    rw [map_mul, ha, one_mul]
    exact hb'
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    refine ⟨by rw [Units.val_inv_eq_inv_val, map_inv₀, ha, inv_one], ?_⟩
    have he : (a : F)⁻¹ - 1 = -((a : F)⁻¹ * ((a : F) - 1)) := by
      rw [mul_sub, inv_mul_cancel₀ a.ne_zero, mul_one]
      ring
    rw [Units.val_inv_eq_inv_val, he, AbsoluteValue.map_neg, map_mul, map_inv₀, ha, inv_one,
      one_mul]
    exact ha'

/-- The `n`-th powers of units of absolute value `1`. -/
def kpUnitPowers (n : ℕ) : Subgroup Fˣ :=
  (kpAbsOneUnits F).map (powMonoidHom n)

/-- The `n`-th powers of units of absolute value `1`, as a subset of the field. -/
def kpUnitPowerSet (n : ℕ) : Set F :=
  {u | ∃ y : Fˣ, ‖(y : F)‖ₐ = 1 ∧ (y : F) ^ n = u}

variable {F}

theorem image_kpAbsOneUnits :
    Units.val '' (kpAbsOneUnits F : Set Fˣ) = {x : F | ‖x‖ₐ = 1} := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hx
    exact ⟨Units.mk0 x hx0, hx, rfl⟩

theorem image_kpPrincipalUnits (k : ℕ) :
    Units.val '' (kpPrincipalUnits F k : Set Fˣ) =
      {x : F | ‖x‖ₐ = 1 ∧ ‖x - 1‖ₐ ≤ 𝔮⁻¹ ^ k} := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hx
    exact ⟨Units.mk0 x hx0, hx, rfl⟩

theorem image_kpUnitPowers (n : ℕ) :
    Units.val '' (kpUnitPowers F n : Set Fˣ) = kpUnitPowerSet F n := by
  ext x
  constructor
  · rintro ⟨z, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨y, hy, by simp⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y ^ n, ⟨y, hy, rfl⟩, by simp⟩

theorem residueAbs_of_mem_kpUnitPowerSet {n : ℕ} {u : F} (hu : u ∈ kpUnitPowerSet F n) :
    ‖u‖ₐ = 1 := by
  obtain ⟨y, hy, rfl⟩ := hu
  rw [map_pow, hy, one_pow]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem image_inf {H K : Subgroup Fˣ} :
    Units.val '' ((H ⊓ K : Subgroup Fˣ) : Set Fˣ) =
      Units.val '' (H : Set Fˣ) ∩ Units.val '' (K : Set Fˣ) := by
  rw [Subgroup.coe_inf, Set.image_inter Units.val_injective]

/-- The `n`-th powers of units within distance `q^{-k}` of `1`. -/
theorem image_kpPrincipalUnits_inf_kpUnitPowers (n k : ℕ) :
    Units.val '' ((kpPrincipalUnits F k ⊓ kpUnitPowers F n : Subgroup Fˣ) : Set Fˣ) =
      kpUnitPowerSet F n ∩ {u : F | ‖u - 1‖ₐ ≤ 𝔮⁻¹ ^ k} := by
  rw [image_inf, image_kpPrincipalUnits, image_kpUnitPowers]
  ext u
  constructor
  · rintro ⟨⟨-, h⟩, hu⟩
    exact ⟨hu, h⟩
  · rintro ⟨hu, h⟩
    exact ⟨⟨residueAbs_of_mem_kpUnitPowerSet hu, h⟩, hu⟩

/-- For `k ≥ 1`, the units whose `n`-th power lies within distance `q^{-k}` of `1`. -/
theorem image_comap_kpPrincipalUnits_inf {n : ℕ} (hn : n ≠ 0) {k : ℕ} (hk : k ≠ 0) :
    Units.val '' (((kpPrincipalUnits F k).comap (powMonoidHom n) ⊓ kpAbsOneUnits F :
        Subgroup Fˣ) : Set Fˣ) = {x : F | ‖x ^ n - 1‖ₐ ≤ 𝔮⁻¹ ^ k} := by
  ext x
  constructor
  · rintro ⟨y, ⟨⟨-, hy⟩, -⟩, rfl⟩
    simpa using hy
  · intro hx
    have hlt : ‖x ^ n - 1‖ₐ < 1 :=
      lt_of_le_of_lt hx (pow_lt_one₀ residueCard_inv_pos.le residueCard_inv_lt_one hk)
    have hxn : ‖x ^ n‖ₐ = 1 := residueAbs_eq_one_of_sub_one_lt hlt
    have hx1 : ‖x‖ₐ = 1 := by
      rw [map_pow] at hxn
      exact (pow_eq_one_iff_of_nonneg (AbsoluteValue.nonneg _ x) hn).mp hxn
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hx1
    refine ⟨Units.mk0 x hx0, ⟨⟨?_, ?_⟩, hx1⟩, rfl⟩
    · simp only [powMonoidHom_apply, Units.val_pow_eq_pow_val, Units.val_mk0]
      rw [map_pow, hx1, one_pow]
    · simpa using hx

/-- The index of `Wₖ = W ∩ (1 + 𝔭ᵏ)` in `W` equals that of its preimage `Pₖ` under the `n`-th
power map in the units of absolute value `1`. -/
theorem relIndex_kpPrincipalUnits_inf_kpUnitPowers (n k : ℕ) :
    (kpPrincipalUnits F k ⊓ kpUnitPowers F n).relIndex (kpUnitPowers F n) =
      ((kpPrincipalUnits F k).comap (powMonoidHom n) ⊓ kpAbsOneUnits F).relIndex
        (kpAbsOneUnits F) := by
  rw [Subgroup.inf_relIndex_right, Subgroup.inf_relIndex_right, Subgroup.relIndex_comap]
  rfl

end Subgroups

/-! ### Closed sets -/

section Closed

theorem kpUnitPowerSet_eq_image (n : ℕ) :
    kpUnitPowerSet F n = (fun x : F => x ^ n) '' {x : F | ‖x‖ₐ = 1} := by
  ext u
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hx
    exact ⟨Units.mk0 x hx0, hx, rfl⟩

theorem isCompact_residueAbsSphere : IsCompact {x : F | ‖x‖ₐ = 1} :=
  (isCompact_residueAbsBall 1).of_isClosed_subset
    (isClosed_eq continuous_residueAbs continuous_const)
    fun x (hx : ‖x‖ₐ = 1) => show ‖x‖ₐ ≤ 1 from hx.le

/-- The `n`-th powers of units of absolute value `1` form a compact, hence closed, set. -/
theorem isClosed_kpUnitPowerSet (n : ℕ) : IsClosed (kpUnitPowerSet F n) := by
  rw [kpUnitPowerSet_eq_image]
  exact (isCompact_residueAbsSphere.image (continuous_pow n)).isClosed

theorem isClosed_residueAbs_comp_le {f : F → F} (hf : Continuous f) (R : ℝ) :
    IsClosed {x : F | ‖f x‖ₐ ≤ R} :=
  isClosed_le (continuous_residueAbs.comp hf) continuous_const

theorem kpUnitPowers_le_kpAbsOneUnits (n : ℕ) : kpUnitPowers F n ≤ kpAbsOneUnits F := by
  rintro _ ⟨y, hy, rfl⟩
  show ‖((y ^ n : Fˣ) : F)‖ₐ = 1
  rw [Units.val_pow_eq_pow_val, map_pow]
  rw [show ‖(y : F)‖ₐ = 1 from hy, one_pow]

end Closed

/-! ### Haar measure: scaling, balls and the index formula -/

section Measure

variable [MeasurableSpace F] [BorelSpace F] (μ : Measure F) [μ.IsAddHaarMeasure]

/-- Additive Haar measure under multiplication. -/
theorem measure_preimage_mul_left {d : F} (hd : d ≠ 0) {A : Set F} (hA : MeasurableSet A) :
    μ ((fun x => d * x) ⁻¹' A) = ENNReal.ofReal (‖d‖ₐ⁻¹) * μ A := by
  rw [← Measure.map_apply (measurable_const_mul d) hA, BaseChange.map_mul_residueAbsolute F μ d hd,
    Measure.coe_nnreal_smul_apply, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_inv]
  rfl

/-- The closed ball of radius `q^{-k}` around `a` has measure `q^{-k}` times that of the unit
ball. -/
theorem measure_residueAbs_sub_le (a : F) (k : ℕ) :
    μ {x : F | ‖x - a‖ₐ ≤ 𝔮⁻¹ ^ k} = ENNReal.ofReal (𝔮⁻¹ ^ k) * μ {x : F | ‖x‖ₐ ≤ 1} := by
  set ϖ := LocalField.uniformizer F
  have hϖ : ϖ ≠ 0 := LocalField.uniformizer_ne_zero F
  have h₁ : {x : F | ‖x - a‖ₐ ≤ 𝔮⁻¹ ^ k} = (fun x => -a + x) ⁻¹' {x : F | ‖x‖ₐ ≤ 𝔮⁻¹ ^ k} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    rw [neg_add_eq_sub]
  have hpos : (0 : ℝ) < 𝔮⁻¹ ^ k := pow_pos residueCard_inv_pos k
  have h₂ : {x : F | ‖x‖ₐ ≤ 𝔮⁻¹ ^ k} = (fun x => (ϖ ^ k)⁻¹ * x) ⁻¹' {x : F | ‖x‖ₐ ≤ 1} := by
    ext x
    have hϖabs : ‖ϖ‖ₐ = 𝔮⁻¹ := residueAbs_uniformizer
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, map_mul, map_inv₀, map_pow]
    rw [hϖabs, inv_mul_le_iff₀ hpos, mul_one]
  rw [h₁, measure_preimage_add, h₂,
    measure_preimage_mul_left μ (inv_ne_zero (pow_ne_zero k hϖ)) (measurableSet_residueAbsBall 1),
    map_inv₀, map_pow, residueAbs_uniformizer, inv_inv]

omit [BorelSpace F] in
theorem measure_residueAbsBall_ne_top (R : ℝ) : μ {x : F | ‖x‖ₐ ≤ R} ≠ ∞ :=
  (isCompact_residueAbsBall R).measure_lt_top.ne

theorem measurableSet_residueAbsSphere : MeasurableSet {x : F | ‖x‖ₐ = 1} :=
  (isClosed_eq continuous_residueAbs continuous_const).measurableSet

/-- The units of absolute value `1` have measure `(1 - q⁻¹)` times that of the unit ball. -/
theorem measureReal_residueAbs_eq_one :
    μ.real {x : F | ‖x‖ₐ = 1} = (1 - 𝔮⁻¹) * μ.real {x : F | ‖x‖ₐ ≤ 1} := by
  have hsub : {x : F | ‖x - 0‖ₐ ≤ 𝔮⁻¹ ^ 1} ⊆ {x : F | ‖x‖ₐ ≤ 1} := by
    intro x hx
    simp only [Set.mem_ofPred_eq, sub_zero, pow_one] at hx ⊢
    exact hx.trans residueCard_inv_lt_one.le
  have hsplit : {x : F | ‖x‖ₐ = 1} = {x : F | ‖x‖ₐ ≤ 1} \ {x : F | ‖x - 0‖ₐ ≤ 𝔮⁻¹ ^ 1} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, sub_zero, pow_one]
    constructor
    · intro h
      rw [h]
      exact ⟨le_rfl, not_le.mpr residueCard_inv_lt_one⟩
    · rintro ⟨h₁, h₂⟩
      by_contra h
      exact h₂ (residueAbs_le_inv_of_lt_one (lt_of_le_of_ne h₁ h))
  have hm : MeasurableSet {x : F | ‖x - 0‖ₐ ≤ 𝔮⁻¹ ^ 1} := by
    simp only [sub_zero]
    exact measurableSet_residueAbsBall _
  rw [hsplit, measureReal_sdiff hsub hm (measure_residueAbsBall_ne_top μ 1), measureReal_def, measureReal_def, measure_residueAbs_sub_le μ 0 1, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg residueCard_inv_pos.le 1), pow_one]
  ring

/-! #### Cosets of subgroups of units of absolute value one -/

section Index

variable {G H : Subgroup Fˣ}

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F]
  [BorelSpace F] in
/-- The field elements of the coset `g (H ∩ G)` of `G`, written as a preimage under
multiplication by `g⁻¹`. -/
private theorem mem_preimage_coset_iff (hHG : H ≤ G) (g : G) (x : F) :
    x ∈ (fun x => ((g : Fˣ) : F)⁻¹ * x) ⁻¹' (Units.val '' (H : Set Fˣ)) ↔
      ∃ g' : G, ((g' : Fˣ) : F) = x ∧
        (QuotientGroup.mk g' : G ⧸ H.subgroupOf G) = QuotientGroup.mk g := by
  simp only [Set.mem_preimage, Set.mem_image, SetLike.mem_coe]
  constructor
  · rintro ⟨h, hh, hhx⟩
    refine ⟨g * ⟨h, hHG hh⟩, ?_, ?_⟩
    · simp only [Subgroup.coe_mul, Units.val_mul]
      rw [hhx, mul_inv_cancel_left₀ (g : Fˣ).ne_zero]
    · rw [eq_comm, QuotientGroup.eq, inv_mul_cancel_left, Subgroup.mem_subgroupOf]
      exact hh
  · rintro ⟨g', hg'x, hg'⟩
    have hmem := QuotientGroup.eq.mp hg'.symm
    rw [Subgroup.mem_subgroupOf] at hmem
    refine ⟨((g⁻¹ * g' : G) : Fˣ), hmem, ?_⟩
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul, Units.val_inv_eq_inv_val]
    rw [hg'x]

private theorem measure_preimage_coset (hG : ∀ g ∈ G, ‖(g : F)‖ₐ = 1)
    (hH : MeasurableSet (Units.val '' (H : Set Fˣ))) (g : G) :
    μ ((fun x => ((g : Fˣ) : F)⁻¹ * x) ⁻¹' (Units.val '' (H : Set Fˣ))) =
      μ (Units.val '' (H : Set Fˣ)) := by
  rw [measure_preimage_mul_left μ (inv_ne_zero (g : Fˣ).ne_zero) hH, map_inv₀, inv_inv,
    hG g g.2, ENNReal.ofReal_one, one_mul]

private theorem measurableSet_preimage_coset (hH : MeasurableSet (Units.val '' (H : Set Fˣ)))
    (g : G) :
    MeasurableSet ((fun x => ((g : Fˣ) : F)⁻¹ * x) ⁻¹' (Units.val '' (H : Set Fˣ))) :=
  measurable_const_mul _ hH

/-- The coset sets indexed by the quotient. -/
private def cosetSet (H G : Subgroup Fˣ) (c : G ⧸ H.subgroupOf G) : Set F :=
  (fun x => ((c.out : G) : Fˣ)⁻¹ * (x : F)) ⁻¹' (Units.val '' (H : Set Fˣ))

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F]
  [BorelSpace F] in
private theorem mem_cosetSet_iff (hHG : H ≤ G) (c : G ⧸ H.subgroupOf G) (x : F) :
    x ∈ cosetSet H G c ↔
      ∃ g' : G, ((g' : Fˣ) : F) = x ∧ (QuotientGroup.mk g' : G ⧸ H.subgroupOf G) = c := by
  have h := mem_preimage_coset_iff hHG c.out x
  rw [QuotientGroup.out_eq'] at h
  simpa only [cosetSet, Units.val_inv_eq_inv_val] using h

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F]
  [BorelSpace F] in
private theorem pairwise_disjoint_cosetSet (hHG : H ≤ G) :
    Pairwise (Function.onFun Disjoint (cosetSet H G)) := by
  intro c c' hcc'
  rw [Function.onFun, Set.disjoint_left]
  intro x hx hx'
  obtain ⟨g, hgx, hgc⟩ := (mem_cosetSet_iff hHG c x).mp hx
  obtain ⟨g', hg'x, hg'c⟩ := (mem_cosetSet_iff hHG c' x).mp hx'
  have hgg : g = g' := Subtype.ext (Units.ext (hgx.trans hg'x.symm))
  exact hcc' (hgc.symm.trans (hgg ▸ hg'c))

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F]
  [BorelSpace F] in
private theorem iUnion_cosetSet (hHG : H ≤ G) :
    ⋃ c, cosetSet H G c = Units.val '' (G : Set Fˣ) := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_image, SetLike.mem_coe]
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨g, hgx, -⟩ := (mem_cosetSet_iff hHG c x).mp hc
    exact ⟨g, g.2, hgx⟩
  · rintro ⟨g, hg, rfl⟩
    exact ⟨QuotientGroup.mk ⟨g, hg⟩, (mem_cosetSet_iff hHG _ _).mpr ⟨⟨g, hg⟩, rfl, rfl⟩⟩

private theorem measure_cosetSet (hG : ∀ g ∈ G, ‖(g : F)‖ₐ = 1)
    (hH : MeasurableSet (Units.val '' (H : Set Fˣ))) (c : G ⧸ H.subgroupOf G) :
    μ (cosetSet H G c) = μ (Units.val '' (H : Set Fˣ)) := by
  have h := measure_preimage_coset μ hG hH c.out
  simpa only [cosetSet, Units.val_inv_eq_inv_val] using h

private theorem measurableSet_cosetSet (hH : MeasurableSet (Units.val '' (H : Set Fˣ)))
    (c : G ⧸ H.subgroupOf G) : MeasurableSet (cosetSet H G c) := by
  have h := measurableSet_preimage_coset hH c.out
  simpa only [cosetSet, Units.val_inv_eq_inv_val] using h

/-- A subgroup of positive measure has finite index in a subgroup of finite measure, when the
larger subgroup consists of units of absolute value `1`. -/
theorem relIndex_ne_zero_of_measure (hHG : H ≤ G) (hG : ∀ g ∈ G, ‖(g : F)‖ₐ = 1)
    (hH : MeasurableSet (Units.val '' (H : Set Fˣ)))
    (h0 : μ (Units.val '' (H : Set Fˣ)) ≠ 0) (htop : μ (Units.val '' (G : Set Fˣ)) ≠ ∞) :
    H.relIndex G ≠ 0 := by
  intro hzero
  have hinf : Infinite (G ⧸ H.subgroupOf G) := by
    rw [Subgroup.relIndex, Subgroup.index, Nat.card_eq_zero] at hzero
    rcases hzero with h | h
    · exact absurd h (not_isEmpty_of_nonempty _)
    · exact h
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_mul_gt h0 htop
  obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq (G ⧸ H.subgroupOf G) N
  have hU : μ (⋃ c ∈ s, cosetSet H G c) = N * μ (Units.val '' (H : Set Fˣ)) := by
    rw [measure_biUnion_finset (fun c _ c' _ h => pairwise_disjoint_cosetSet hHG h)
      (fun c _ => measurableSet_cosetSet hH c)]
    simp only [measure_cosetSet μ hG hH, Finset.sum_const, hs, nsmul_eq_mul]
  have hle : μ (⋃ c ∈ s, cosetSet H G c) ≤ μ (Units.val '' (G : Set Fˣ)) := by
    apply measure_mono
    rw [← iUnion_cosetSet hHG]
    exact Set.iUnion₂_subset fun c _ => Set.subset_iUnion (cosetSet H G) c
  rw [hU] at hle
  exact absurd hle (not_le.mpr hN)

/-- The index formula `μ(G) = [G : H] μ(H)` for subgroups of units of absolute value `1`. -/
theorem measure_eq_relIndex_mul (hHG : H ≤ G) (hG : ∀ g ∈ G, ‖(g : F)‖ₐ = 1)
    (hH : MeasurableSet (Units.val '' (H : Set Fˣ))) (hfin : H.relIndex G ≠ 0) :
    μ (Units.val '' (G : Set Fˣ)) = H.relIndex G * μ (Units.val '' (H : Set Fˣ)) := by
  have hfinQ : Finite (G ⧸ H.subgroupOf G) := by
    rw [Subgroup.relIndex, Subgroup.index] at hfin
    exact (Nat.card_ne_zero.mp hfin).2
  let := Fintype.ofFinite (G ⧸ H.subgroupOf G)
  rw [← iUnion_cosetSet hHG, measure_iUnion (pairwise_disjoint_cosetSet hHG)
    (measurableSet_cosetSet hH), tsum_fintype]
  simp only [measure_cosetSet μ hG hH, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Subgroup.relIndex, Subgroup.index, Nat.card_eq_fintype_card]

end Index

/-! #### The index relation between `n`-th powers and their preimages -/

section PowerIndex

variable {n : ℕ}

omit [BorelSpace F] in
theorem measure_residueAbsSphere_ne_top : μ {x : F | ‖x‖ₐ = 1} ≠ ∞ :=
  ne_top_of_le_ne_top (measure_residueAbsBall_ne_top μ 1)
    (measure_mono fun x (hx : ‖x‖ₐ = 1) => show ‖x‖ₐ ≤ 1 from hx.le)

omit [BorelSpace F] in
theorem measure_residueAbsBall_one_ne_zero : μ {x : F | ‖x‖ₐ ≤ 1} ≠ 0 := by
  have h := measureReal_residueAbsBall_one_pos μ
  rw [measureReal_def] at h
  exact (ENNReal.toReal_pos_iff.mp h).1.ne'

/-- The set `Pₖ` of `x` with `|xⁿ - 1| ≤ q^{-k}` has positive measure: it contains the ball of
radius `q^{-k}` around `1`. -/
theorem measure_residueAbs_pow_sub_one_le_ne_zero {k : ℕ} (hk : k ≠ 0) :
    μ {x : F | ‖x ^ n - 1‖ₐ ≤ 𝔮⁻¹ ^ k} ≠ 0 := by
  have hsub : {x : F | ‖x - 1‖ₐ ≤ 𝔮⁻¹ ^ k} ⊆ {x : F | ‖x ^ n - 1‖ₐ ≤ 𝔮⁻¹ ^ k} := by
    intro x (hx : ‖x - 1‖ₐ ≤ 𝔮⁻¹ ^ k)
    have hlt : ‖x - 1‖ₐ < 1 :=
      lt_of_le_of_lt hx (pow_lt_one₀ residueCard_inv_pos.le residueCard_inv_lt_one hk)
    have hx1 : ‖x‖ₐ = 1 := residueAbs_eq_one_of_sub_one_lt hlt
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hx1
    have hmem : Units.mk0 x hx0 ∈ kpPrincipalUnits F k := ⟨hx1, hx⟩
    have hpow := (kpPrincipalUnits F k).pow_mem hmem n
    have h₂ : ‖((Units.mk0 x hx0 ^ n : Fˣ) : F) - 1‖ₐ ≤ 𝔮⁻¹ ^ k := hpow.2
    simpa using h₂
  intro h0
  have h₁ := measure_mono_null hsub h0
  rw [measure_residueAbs_sub_le μ 1 k] at h₁
  rcases mul_eq_zero.mp h₁ with h₂ | h₂
  · rw [ENNReal.ofReal_eq_zero] at h₂
    exact absurd h₂ (not_le.mpr (pow_pos residueCard_inv_pos k))
  · exact measure_residueAbsBall_one_ne_zero μ h₂

/-- The index relation `μ(W ∩ (1 + 𝔭ᵏ)) μ(O^×) = μ(W) μ(Pₖ)` for `k ≥ 1`, where `W` is the set of
`n`-th powers of units of absolute value `1` and `Pₖ = {x : |xⁿ - 1| ≤ q^{-k}}`. -/
theorem measure_kpUnitPowerSet_inter_mul (hn : n ≠ 0) {k : ℕ} (hk : k ≠ 0) :
    μ (kpUnitPowerSet F n ∩ {u : F | ‖u - 1‖ₐ ≤ 𝔮⁻¹ ^ k}) * μ {x : F | ‖x‖ₐ = 1} =
      μ (kpUnitPowerSet F n) * μ {x : F | ‖x ^ n - 1‖ₐ ≤ 𝔮⁻¹ ^ k} := by
  have hP : MeasurableSet {x : F | ‖x ^ n - 1‖ₐ ≤ 𝔮⁻¹ ^ k} :=
    (isClosed_residueAbs_comp_le ((continuous_pow n).sub continuous_const) _).measurableSet
  have hW : MeasurableSet (kpUnitPowerSet F n ∩ {u : F | ‖u - 1‖ₐ ≤ 𝔮⁻¹ ^ k}) :=
    ((isClosed_kpUnitPowerSet n).inter
      (isClosed_residueAbs_comp_le (continuous_id.sub continuous_const) _)).measurableSet
  have hI : ((kpPrincipalUnits F k).comap (powMonoidHom n) ⊓ kpAbsOneUnits F).relIndex
      (kpAbsOneUnits F) ≠ 0 := by
    apply relIndex_ne_zero_of_measure μ inf_le_right (fun g hg => hg)
    · rw [image_comap_kpPrincipalUnits_inf hn hk]
      exact hP
    · rw [image_comap_kpPrincipalUnits_inf hn hk]
      exact measure_residueAbs_pow_sub_one_le_ne_zero μ hk
    · rw [image_kpAbsOneUnits]
      exact measure_residueAbsSphere_ne_top μ
  have h₁ := measure_eq_relIndex_mul μ (H := (kpPrincipalUnits F k).comap (powMonoidHom n) ⊓
    kpAbsOneUnits F) (G := kpAbsOneUnits F) inf_le_right (fun g hg => hg)
    (by rw [image_comap_kpPrincipalUnits_inf hn hk]; exact hP) hI
  have h₂ := measure_eq_relIndex_mul μ (H := kpPrincipalUnits F k ⊓ kpUnitPowers F n)
    (G := kpUnitPowers F n) inf_le_right (fun g hg => kpUnitPowers_le_kpAbsOneUnits n hg)
    (by rw [image_kpPrincipalUnits_inf_kpUnitPowers]; exact hW)
    (by rw [relIndex_kpPrincipalUnits_inf_kpUnitPowers]; exact hI)
  rw [image_kpAbsOneUnits, image_comap_kpPrincipalUnits_inf hn hk] at h₁
  rw [image_kpUnitPowers, image_kpPrincipalUnits_inf_kpUnitPowers,
    relIndex_kpPrincipalUnits_inf_kpUnitPowers] at h₂
  rw [h₁, h₂]
  ring

end PowerIndex

end Measure

/-! ### Counting the depth of `xⁿ - 1` -/

section Depth

variable (F) in
/-- The number of `i ≥ 0` with `a ≤ q^{-(i+1)}`, as an extended nonnegative real: it is `m` for
`a = q^{-m}`, `∞` for `a = 0` and `0` for `a > q⁻¹`. -/
def kpDepthCount (a : ℝ) : ℝ≥0∞ :=
  ∑' i : ℕ, if a ≤ 𝔮⁻¹ ^ (i + 1) then 1 else 0

theorem kpDepthCount_zero : kpDepthCount F 0 = ∞ := by
  unfold kpDepthCount
  have h : ∀ i : ℕ, (if (0 : ℝ) ≤ 𝔮⁻¹ ^ (i + 1) then (1 : ℝ≥0∞) else 0) = 1 := fun i =>
    ite_eq_left_iff.mpr fun h => absurd (pow_nonneg residueCard_inv_pos.le (i + 1)) h
  simp_rw [h]
  exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero

theorem kpDepthCount_inv_pow (m : ℕ) : kpDepthCount F (𝔮⁻¹ ^ m) = m := by
  unfold kpDepthCount
  have h : ∀ i : ℕ, (if 𝔮⁻¹ ^ m ≤ 𝔮⁻¹ ^ (i + 1) then (1 : ℝ≥0∞) else 0) =
      if i < m then 1 else 0 := by
    intro i
    simp only [pow_le_pow_iff_right_of_lt_one₀ residueCard_inv_pos residueCard_inv_lt_one,
      Nat.add_one_le_iff]
  simp_rw [h]
  rw [tsum_eq_sum (s := Finset.range m) fun i hi =>
    ite_eq_right_iff.mpr fun h => absurd (Finset.mem_range.mpr h) hi]
  rw [Finset.sum_congr rfl fun (i : ℕ) (hi : i ∈ Finset.range m) =>
    ite_eq_left_iff.mpr fun h => absurd (Finset.mem_range.mp hi) h]
  simp

theorem kpDepthCount_of_inv_lt {a : ℝ} (ha : 𝔮⁻¹ < a) : kpDepthCount F a = 0 := by
  unfold kpDepthCount
  apply ENNReal.tsum_eq_zero.mpr
  intro i
  apply ite_eq_right_iff.mpr
  intro h
  have : 𝔮⁻¹ ^ (i + 1) ≤ 𝔮⁻¹ := by
    calc 𝔮⁻¹ ^ (i + 1) ≤ 𝔮⁻¹ ^ 1 :=
          pow_le_pow_of_le_one residueCard_inv_pos.le residueCard_inv_lt_one.le (by omega)
      _ = 𝔮⁻¹ := pow_one _
  linarith

theorem kpDepthCount_eq_tsum_indicator (f : F → F) (x : F) :
    kpDepthCount F ‖f x‖ₐ = ∑' i : ℕ, {y : F | ‖f y‖ₐ ≤ 𝔮⁻¹ ^ (i + 1)}.indicator 1 x := by
  unfold kpDepthCount
  refine tsum_congr fun i => ?_
  by_cases h : ‖f x‖ₐ ≤ 𝔮⁻¹ ^ (i + 1)
  · rw [ite_eq_left_iff.mpr fun h' => absurd h h', Set.indicator_of_mem (show x ∈ _ from h),
      Pi.one_apply]
  · rw [ite_eq_right_iff.mpr fun h' => absurd h' h, Set.indicator_of_notMem (show x ∉ _ from h)]

/-- With `n` distinct `n`-th roots of unity, `xⁿ - 1 = ∏_z (x - z)` gives the additivity of the
depth: `#{i : |xⁿ - 1| ≤ q^{-(i+1)}} = ∑_z #{i : |x - z| ≤ q^{-(i+1)}}`. -/
theorem kpDepthCount_pow_sub_one {n : ℕ} (hn : n ≠ 0) {ζ : F} (hζ : IsPrimitiveRoot ζ n)
    (x : F) :
    kpDepthCount F ‖x ^ n - 1‖ₐ =
      ∑ z ∈ Polynomial.nthRootsFinset n (1 : F), kpDepthCount F ‖x - z‖ₐ := by
  have hpos : 0 < n := Nat.pos_of_ne_zero hn
  have hprod : x ^ n - 1 = ∏ z ∈ Polynomial.nthRootsFinset n (1 : F), (x - z) := by
    have h := congrArg (Polynomial.eval x) (Polynomial.X_pow_sub_one_eq_prod hpos hζ)
    simpa [Polynomial.eval_prod] using h
  have hroot : ∀ z ∈ Polynomial.nthRootsFinset n (1 : F), z ^ n = 1 := fun z hz =>
    (Polynomial.mem_nthRootsFinset hpos 1).mp hz
  by_cases hx1 : x ^ n = 1
  · have hxmem : x ∈ Polynomial.nthRootsFinset n (1 : F) :=
      (Polynomial.mem_nthRootsFinset hpos 1).mpr hx1
    rw [hx1, sub_self, map_zero, kpDepthCount_zero]
    symm
    rw [eq_top_iff]
    calc ∞ = kpDepthCount F ‖x - x‖ₐ := by rw [sub_self, map_zero, kpDepthCount_zero]
      _ ≤ _ := Finset.single_le_sum (f := fun z => kpDepthCount F ‖x - z‖ₐ)
          (fun _ _ => zero_le) hxmem
  by_cases hx : 1 < ‖x‖ₐ
  · have h₀ : kpDepthCount F ‖x ^ n - 1‖ₐ = 0 := by
      apply kpDepthCount_of_inv_lt
      by_contra hle
      replace hle := not_lt.mp hle
      have h₁ := residueAbs_eq_one_of_sub_one_lt (hle.trans_lt residueCard_inv_lt_one)
      rw [map_pow] at h₁
      have h₂ := (pow_eq_one_iff_of_nonneg (AbsoluteValue.nonneg _ x) hn).mp h₁
      linarith
    rw [h₀]
    symm
    apply Finset.sum_eq_zero
    intro z hz
    apply kpDepthCount_of_inv_lt
    by_contra hle
    replace hle := not_lt.mp hle
    have hz1 : ‖z‖ₐ = 1 := residueAbs_eq_one_of_pow_eq_one hn (hroot z hz)
    have h₁ := LocalField.residueNormalizedAbsoluteValue_add_le_max F (x - z) z
    rw [sub_add_cancel] at h₁
    have h₂ : ‖x‖ₐ ≤ 1 := h₁.trans (max_le (hle.trans residueCard_inv_lt_one.le) hz1.le)
    linarith
  · replace hx := not_lt.mp hx
    have hm : ∀ z ∈ Polynomial.nthRootsFinset n (1 : F), ∃ m : ℕ, ‖x - z‖ₐ = 𝔮⁻¹ ^ m := by
      intro z hz
      have hxz : x - z ≠ 0 := fun h => hx1 (by rw [sub_eq_zero.mp h]; exact hroot z hz)
      apply exists_residueAbs_eq_inv_pow hxz
      have h₁ := LocalField.residueNormalizedAbsoluteValue_add_le_max F x (-z)
      rw [← sub_eq_add_neg, AbsoluteValue.map_neg, residueAbs_eq_one_of_pow_eq_one hn (hroot z hz)]
        at h₁
      exact h₁.trans (max_le hx le_rfl)
    choose! m hm using hm
    have habs : ‖x ^ n - 1‖ₐ = 𝔮⁻¹ ^ (∑ z ∈ Polynomial.nthRootsFinset n (1 : F), m z) := by
      rw [hprod, map_prod, ← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_congr rfl hm
    rw [habs, kpDepthCount_inv_pow, Nat.cast_sum]
    exact Finset.sum_congr rfl fun z hz => by rw [hm z hz, kpDepthCount_inv_pow]

end Depth

/-! ### The series of measures -/

section Series

variable [MeasurableSpace F] [BorelSpace F] (μ : Measure F) [μ.IsAddHaarMeasure]

theorem measurable_kpDepthCount_comp {f : F → F} (hf : Continuous f) :
    Measurable fun x => kpDepthCount F ‖f x‖ₐ := by
  rw [show (fun x => kpDepthCount F ‖f x‖ₐ) =
      fun x => ∑' i : ℕ, {y : F | ‖f y‖ₐ ≤ 𝔮⁻¹ ^ (i + 1)}.indicator 1 x from
    funext (kpDepthCount_eq_tsum_indicator f)]
  exact Measurable.tsum fun i =>
    measurable_one.indicator (isClosed_residueAbs_comp_le hf _).measurableSet

omit [μ.IsAddHaarMeasure] in
theorem lintegral_kpDepthCount_comp {f : F → F} (hf : Continuous f) :
    ∫⁻ x, kpDepthCount F ‖f x‖ₐ ∂μ = ∑' i : ℕ, μ {x : F | ‖f x‖ₐ ≤ 𝔮⁻¹ ^ (i + 1)} := by
  simp_rw [kpDepthCount_eq_tsum_indicator f]
  rw [lintegral_tsum fun i =>
    (measurable_one.indicator (isClosed_residueAbs_comp_le hf _).measurableSet).aemeasurable]
  congr 1
  funext i
  exact lintegral_indicator_one (isClosed_residueAbs_comp_le hf _).measurableSet

omit [MeasurableSpace F] [BorelSpace F] in
/-- `∑_{i ≥ 0} q^{-(i+1)} = 1/(q - 1)`. -/
theorem hasSum_residueCard_inv_pow_succ :
    HasSum (fun i : ℕ => 𝔮⁻¹ ^ (i + 1)) (𝔮 - 1)⁻¹ := by
  have h := (hasSum_geometric_of_lt_one (residueCard_inv_pos (F := F)).le
    residueCard_inv_lt_one).mul_right 𝔮⁻¹
  have hq : 𝔮 - 1 ≠ 0 := (sub_pos.mpr one_lt_residueCard).ne'
  have hq0 : 𝔮 ≠ 0 := residueCard_pos.ne'
  convert h using 1
  · funext i
    rw [pow_succ]
  · field_simp

/-- The sum over `i` of the measures of the balls of radius `q^{-(i+1)}` around a point. -/
theorem lintegral_kpDepthCount_residueAbs_sub (a : F) :
    ∫⁻ x, kpDepthCount F ‖x - a‖ₐ ∂μ =
      ENNReal.ofReal (𝔮 - 1)⁻¹ * μ {x : F | ‖x‖ₐ ≤ 1} := by
  have h := lintegral_kpDepthCount_comp μ (f := fun x => x - a) (continuous_sub_right a)
  beta_reduce at h
  rw [h]
  simp_rw [measure_residueAbs_sub_le μ a]
  rw [ENNReal.tsum_mul_right, ← hasSum_residueCard_inv_pow_succ.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun i => pow_nonneg residueCard_inv_pos.le _)
      hasSum_residueCard_inv_pow_succ.summable]

/-- `∑_{i ≥ 0} μ{x : |xⁿ - 1| ≤ q^{-(i+1)}} = n μ(O) / (q - 1)`, as extended reals. -/
theorem tsum_measure_residueAbs_pow_sub_one_le {n : ℕ} (hn : n ≠ 0) {ζ : F}
    (hζ : IsPrimitiveRoot ζ n) :
    ∑' i : ℕ, μ {x : F | ‖x ^ n - 1‖ₐ ≤ 𝔮⁻¹ ^ (i + 1)} =
      n * (ENNReal.ofReal (𝔮 - 1)⁻¹ * μ {x : F | ‖x‖ₐ ≤ 1}) := by
  have h := lintegral_kpDepthCount_comp μ (f := fun x => x ^ n - 1)
    ((continuous_pow n).sub continuous_const)
  beta_reduce at h
  rw [← h]
  simp_rw [kpDepthCount_pow_sub_one hn hζ]
  rw [lintegral_finsetSum (f := fun z x => kpDepthCount F ‖x - z‖ₐ) _ fun z _ =>
    measurable_kpDepthCount_comp (continuous_sub_right z)]
  simp_rw [lintegral_kpDepthCount_residueAbs_sub μ]
  rw [Finset.sum_const, hζ.card_nthRootsFinset, nsmul_eq_mul]

/-- `∑_{i ≥ 0} μ{x : |xⁿ - 1| ≤ q^{-(i+1)}} = n μ(O) / (q - 1)`. -/
theorem hasSum_measureReal_residueAbs_pow_sub_one_le {n : ℕ} (hn : n ≠ 0) {ζ : F}
    (hζ : IsPrimitiveRoot ζ n) :
    HasSum (fun i : ℕ => μ.real {x : F | ‖x ^ n - 1‖ₐ ≤ 𝔮⁻¹ ^ (i + 1)})
      (n * ((𝔮 - 1)⁻¹ * μ.real {x : F | ‖x‖ₐ ≤ 1})) := by
  have h := tsum_measure_residueAbs_pow_sub_one_le μ hn hζ
  have hne : ∑' i : ℕ, μ {x : F | ‖x ^ n - 1‖ₐ ≤ 𝔮⁻¹ ^ (i + 1)} ≠ ∞ := by
    rw [h]
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top n)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_residueAbsBall_ne_top μ 1))
  have hval : ∑' i : ℕ, (μ {x : F | ‖x ^ n - 1‖ₐ ≤ 𝔮⁻¹ ^ (i + 1)}).toReal =
      n * ((𝔮 - 1)⁻¹ * μ.real {x : F | ‖x‖ₐ ≤ 1}) := by
    rw [← ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top hne), h, ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (inv_nonneg.mpr (sub_nonneg.mpr one_lt_residueCard.le)),
      measureReal_def]
  rw [← hval]
  exact ENNReal.hasSum_toReal hne

/-- The measures `mₖ = μ(W ∩ (1 + 𝔭ᵏ))` of the `n`-th powers of units near `1` satisfy
`∑_{i ≥ 0} m_{i+1} = n q μ(W) / (q - 1)²`. -/
theorem hasSum_measureReal_kpUnitPowerSet_inter {n : ℕ} (hn : n ≠ 0) {ζ : F}
    (hζ : IsPrimitiveRoot ζ n) :
    HasSum (fun i : ℕ => μ.real (kpUnitPowerSet F n ∩ {u : F | ‖u - 1‖ₐ ≤ 𝔮⁻¹ ^ (i + 1)}))
      (n * μ.real (kpUnitPowerSet F n) * 𝔮 / (𝔮 - 1) ^ 2) := by
  have hμ₀ := measureReal_residueAbsBall_one_pos μ
  have hμ₁ := measureReal_residueAbs_eq_one μ
  have hq := one_lt_residueCard (F := F)
  have hq1 : 𝔮 - 1 ≠ 0 := (sub_pos.mpr hq).ne'
  have hq0 : 𝔮 ≠ 0 := residueCard_pos.ne'
  have hμ₁pos : 0 < μ.real {x : F | ‖x‖ₐ = 1} := by
    rw [hμ₁]
    exact mul_pos (sub_pos.mpr residueCard_inv_lt_one) hμ₀
  have hm : ∀ i : ℕ,
      μ.real (kpUnitPowerSet F n ∩ {u : F | ‖u - 1‖ₐ ≤ 𝔮⁻¹ ^ (i + 1)}) =
        μ.real (kpUnitPowerSet F n) / μ.real {x : F | ‖x‖ₐ = 1} *
          μ.real {x : F | ‖x ^ n - 1‖ₐ ≤ 𝔮⁻¹ ^ (i + 1)} := by
    intro i
    have h := congrArg ENNReal.toReal
      (measure_kpUnitPowerSet_inter_mul μ hn (k := i + 1) (Nat.add_one_ne_zero i))
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul] at h
    rw [div_mul_eq_mul_div, eq_div_iff hμ₁pos.ne']
    exact h
  simp_rw [hm]
  convert (hasSum_measureReal_residueAbs_pow_sub_one_le μ hn hζ).mul_left
    (μ.real (kpUnitPowerSet F n) / μ.real {x : F | ‖x‖ₐ = 1}) using 1
  rw [hμ₁]
  field_simp

omit [BorelSpace F] in
/-- The `n`-th powers of units of absolute value `1` have positive measure: by Hensel's lemma
they contain a neighbourhood of `1`. -/
theorem measureReal_kpUnitPowerSet_pos {n : ℕ} (hn : (n : F) ≠ 0) :
    0 < μ.real (kpUnitPowerSet F n) := by
  obtain ⟨ϖ, hϖ⟩ := GeneralLinear.Iwasawa.exists_isUniformizingElement F
  obtain ⟨M₁, hM₁⟩ := exists_pow_eq_of_valuation_sub_one_le hϖ hn
  have hn0 : n ≠ 0 := fun h => hn (by simp [h])
  have hϖ1 : ‖(ϖ : F)‖ₐ ≤ 1 := by
    have h := valuation_le_iff_residueAbs_le.mp (show ValuativeRel.valuation F (ϖ : F) ≤
      ValuativeRel.valuation F 1 by rw [map_one]; exact hϖ.1.le)
    rwa [map_one] at h
  set c := ‖(ϖ : F) ^ M₁‖ₐ with hc_def
  have hc : 0 < c := (AbsoluteValue.pos_iff _).mpr (pow_ne_zero M₁ ϖ.ne_zero)
  have hc1 : c ≤ 1 := by
    rw [hc_def, map_pow]
    exact pow_le_one₀ (AbsoluteValue.nonneg _ _) hϖ1
  have hsub : {x : F | ‖x - 1‖ₐ < c} ⊆ kpUnitPowerSet F n := by
    intro x (hx : ‖x - 1‖ₐ < c)
    have hv : ValuativeRel.valuation F (x - 1) ≤ ValuativeRel.valuation F (ϖ : F) ^ M₁ := by
      rw [← map_pow]
      exact valuation_le_iff_residueAbs_le.mpr hx.le
    obtain ⟨w, hw⟩ := hM₁ M₁ le_rfl x hv
    refine ⟨w, ?_, hw⟩
    have hx1 : ‖x‖ₐ = 1 := residueAbs_eq_one_of_sub_one_lt (hx.trans_le hc1)
    rw [← hw, map_pow] at hx1
    exact (pow_eq_one_iff_of_nonneg (AbsoluteValue.nonneg _ _) hn0).mp hx1
  have hopen : IsOpen {x : F | ‖x - 1‖ₐ < c} :=
    isOpen_lt (continuous_residueAbs.comp (continuous_id.sub continuous_const)) continuous_const
  have h1 : (1 : F) ∈ {x : F | ‖x - 1‖ₐ < c} := by
    show ‖(1 : F) - 1‖ₐ < c
    rw [sub_self, map_zero]
    exact hc
  rw [measureReal_def]
  apply ENNReal.toReal_pos
  · apply ne_of_gt
    exact (Measure.measure_pos_of_mem_nhds μ (hopen.mem_nhds h1)).trans_le (measure_mono hsub)
  · exact ne_top_of_le_ne_top (measure_residueAbsBall_ne_top μ 1)
      (measure_mono fun u hu => show ‖u‖ₐ ≤ 1 from (residueAbs_of_mem_kpUnitPowerSet hu).le)

end Series

end Langlands.KazhdanPatterson

end
