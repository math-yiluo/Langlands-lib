import Langlands.Covering.KazhdanPatterson.KPRankOneResidueLimit
import Langlands.Covering.KazhdanPatterson.KPRankOneComposite
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.WithDensity

/-! # Concentration of the normalized tail measure of a finite power class -/

noncomputable section

namespace Langlands.KazhdanPatterson

open MeasureTheory Filter Set ValuativeRel
open GeneralLinear.Iwasawa (IsUniformizingElement)
open Conductor.UnramifiedPrincipalSeries (ord ord_mul ord_zpow ord_uniformizer)
open scoped Classical ENNReal NNReal _root_.Topology

set_option autoImplicit false

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {ϖ : Fˣ} (hϖ : IsUniformizingElement (valuation F) ϖ) {n : ℕ}

local notation "absF" => LocalField.residueNormalizedAbsoluteValue F

/-- The tail in the power class of `ξ`, cut at the absolute value of `ξ`. -/
def kpFinitePowerTail (n : ℕ) (ξ : Fˣ) : Set F :=
  (uniformizerBall ϖ (ord hϖ ξ + 1))ᶜ ∩ powerClassSet n ξ

theorem measurableSet_kpFinitePowerTail [MeasurableSpace F] [BorelSpace F]
    (hn : (n : F) ≠ 0) (ξ : Fˣ) : MeasurableSet (kpFinitePowerTail hϖ n ξ) :=
  (measurableSet_uniformizerBall _).compl.inter (isOpen_powerClassSet hn ξ).measurableSet

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem mem_kpFinitePowerTail (ξ t : Fˣ) :
    (t : F) ∈ kpFinitePowerTail hϖ n ξ ↔
      ord hϖ t ≤ ord hϖ ξ ∧ (t : F) ∈ powerClassSet n ξ := by
  rw [kpFinitePowerTail, mem_inter_iff, mem_compl_iff, units_mem_uniformizerBall_iff hϖ]
  exact and_congr_left' (by omega)

private def tailRep (n : ℕ) (ξ : Fˣ) (k : ℕ) : Fˣ := (ϖ ^ (-(k : ℤ))) ^ n * ξ

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem ord_tailRep (ξ : Fˣ) (k : ℕ) :
    ord hϖ (tailRep (ϖ := ϖ) n ξ k) = ord hϖ ξ - (n : ℤ) * k := by
  rw [tailRep, ord_mul, ord_pow_nat, ord_zpow, ord_uniformizer]
  ring

private def powerTailPiece (n : ℕ) (ξ : Fˣ) (k : ℕ) : Set F :=
  (fun t => ((tailRep (ϖ := ϖ) n ξ k)⁻¹ : Fˣ).val * t) ⁻¹' unitPowerSet F n

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
include hϖ in
private theorem ne_zero_of_mem_powerTailPiece {ξ : Fˣ} {k : ℕ} {t : F}
    (hn : n ≠ 0) (ht : t ∈ powerTailPiece (ϖ := ϖ) n ξ k) : t ≠ 0 := by
  rintro rfl
  change (((tailRep (ϖ := ϖ) n ξ k)⁻¹ : Fˣ).val * 0) ∈ unitPowerSet F n at ht
  rw [mul_zero, mem_unitPowerSet_iff hϖ hn] at ht
  obtain ⟨w, _, hw⟩ := ht
  exact (w ^ n).ne_zero hw

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem mem_powerTailPiece_iff (hn : n ≠ 0) (ξ t : Fˣ) (k : ℕ) :
    (t : F) ∈ powerTailPiece (ϖ := ϖ) n ξ k ↔
      ord hϖ t = ord hϖ ξ - (n : ℤ) * k ∧ (t : F) ∈ powerClassSet n ξ := by
  let τ := tailRep (ϖ := ϖ) n ξ k
  change ((τ⁻¹ : Fˣ).val * t.val) ∈ unitPowerSet F n ↔ _
  rw [← Units.val_mul, mem_unitPowerSet_iff hϖ hn]
  constructor
  · rintro ⟨w, hw, hwt⟩
    have h : τ * w ^ n = t := by
      rw [Units.ext hwt, mul_inv_cancel_left]
    refine ⟨?_, ?_⟩
    · rw [← h, ord_mul, ord_pow_nat, hw, mul_zero, add_zero, ord_tailRep]
    · refine ⟨ϖ ^ (-(k : ℤ)) * w, congrArg Units.val ?_⟩
      rw [← h, mul_pow]
      dsimp only [τ, tailRep]
      ac_rfl
  · rintro ⟨ht, w, hw⟩
    have he : ξ * w ^ n = t := Units.ext hw
    have horw : ord hϖ w = -(k : ℤ) := by
      rw [← he, ord_mul, ord_pow_nat] at ht
      apply mul_left_cancel₀ (show (n : ℤ) ≠ 0 by exact_mod_cast hn)
      linarith
    refine ⟨ϖ ^ (k : ℤ) * w, ?_, congrArg Units.val ?_⟩
    · rw [ord_mul, ord_zpow, ord_uniformizer, mul_one, horw, add_neg_cancel]
    · apply (mul_left_cancel_iff (a := τ)).mp
      rw [mul_inv_cancel_left, ← he]
      dsimp only [τ, tailRep]
      rw [mul_pow, zpow_neg, inv_pow]
      let a := (ϖ ^ (k : ℤ)) ^ n
      change a⁻¹ * ξ * (a * w ^ n) = ξ * w ^ n
      calc
        _ = (a⁻¹ * a) * (ξ * w ^ n) := by ac_rfl
        _ = _ := by rw [inv_mul_cancel, one_mul]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem powerTail_eq_iUnion (hn : n ≠ 0) (ξ : Fˣ) :
    kpFinitePowerTail hϖ n ξ = ⋃ k : ℕ, powerTailPiece (ϖ := ϖ) n ξ k := by
  ext t
  rw [mem_iUnion]
  constructor
  · rintro ⟨ht, w, rfl⟩
    have := mt (units_mem_uniformizerBall_iff hϖ (ξ * w ^ n) (ord hϖ ξ + 1)).mpr ht
    rw [ord_mul, ord_pow_nat] at this
    have hwo : ord hϖ w ≤ 0 := by
      by_contra! h
      have h' := mul_pos (show (0 : ℤ) < n by exact_mod_cast Nat.pos_of_ne_zero hn) h
      omega
    let k := (-ord hϖ w).toNat
    have hk : (k : ℤ) = -ord hϖ w := Int.toNat_of_nonneg (by omega)
    refine ⟨k, (mem_powerTailPiece_iff hϖ hn ξ (ξ * w ^ n) k).mpr ⟨?_, ⟨w, rfl⟩⟩⟩
    rw [hk, ord_mul, ord_pow_nat]
    ring
  · rintro ⟨k, hkt⟩
    let t' := Units.mk0 t (ne_zero_of_mem_powerTailPiece hϖ hn hkt)
    change (t' : F) ∈ kpFinitePowerTail hϖ n ξ
    have h := (mem_powerTailPiece_iff hϖ hn ξ t' k).mp hkt
    exact (mem_kpFinitePowerTail hϖ ξ t').mpr
      ⟨h.1.trans_le (sub_le_self _ (by positivity)), h.2⟩

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
include hϖ in
private theorem pairwiseDisjoint_powerTailPiece (hn : n ≠ 0) (ξ : Fˣ) :
    Pairwise (Function.onFun Disjoint (powerTailPiece (ϖ := ϖ) n ξ)) := by
  intro j k hjk
  rw [Function.onFun, Set.disjoint_left]
  intro t hj hk
  let t' := Units.mk0 t (ne_zero_of_mem_powerTailPiece hϖ hn hj)
  have h1 := (mem_powerTailPiece_iff hϖ hn ξ t' j).mp hj
  have h2 := (mem_powerTailPiece_iff hϖ hn ξ t' k).mp hk
  apply hjk
  exact_mod_cast (mul_left_cancel₀ (show (n : ℤ) ≠ 0 by exact_mod_cast hn)
    (show (n : ℤ) * j = (n : ℤ) * k by linarith [h1.1, h2.1]))

variable [MeasurableSpace F] (μF : Measure F)

/-- Push the positively normalized power density on one tail through inversion.
The density is used for positive parameters. The measure is zero otherwise. -/
def kpFinitePowerTailMeasure (n : ℕ) (ξ : Fˣ) (u : ℝ) : Measure F :=
  if 0 < u then
    (1 - ENNReal.ofReal (absF ϖ ^ ((n : ℝ) * u))) •
      (((μF.restrict (kpFinitePowerTail hϖ n ξ)).withDensity
        (fun t => ENNReal.ofReal (absF t ^ (-1 - u)))).map Inv.inv)
  else 0

/-- In the variable `u`, the local ratio of Euler factors is
`(1 - |ϖ| ^ (n * u)) / (1 - |ϖ| ^ (1 + n * u))`. -/
def kpFiniteEulerTailMeasure (n : ℕ) (ξ : Fˣ) (u : ℝ) : Measure F :=
  ENNReal.ofReal ((1 - absF ϖ ^ (1 + (n : ℝ) * u))⁻¹) •
    kpFinitePowerTailMeasure hϖ μF n ξ u

/-- With the local Euler ratio and volume-one additive Haar measure on the
Borel space, each inverse tail for nonzero `n` in `F`
concentrates at zero with mass `|n| / n` when the field contains all `n`-th roots of unity. -/
def KPFiniteEulerTailConcentrationStatement [BorelSpace F] [μF.IsAddHaarMeasure]
    (n : ℕ) (ξ : Fˣ) : Prop :=
  (n : F) ≠ 0 →
  Nat.card (rootsOfUnity n F) = n →
  μF.real (FML.ringOfIntegers F : Set F) = 1 →
  ∀ ⦃U : Set F⦄, IsOpen U → (0 : F) ∈ U →
    Tendsto (fun u => (kpFiniteEulerTailMeasure hϖ μF n ξ u).real U)
      (𝓝[>] (0 : ℝ)) (𝓝 (absF (n : F) / (n : ℝ)))

variable [BorelSpace F] [μF.IsAddHaarMeasure]

omit [MeasurableSpace F] in
private theorem abs_tailRep_rpow (ξ : Fˣ) (k : ℕ) (u : ℝ) :
    absF (tailRep (ϖ := ϖ) n ξ k) ^ (-u) =
      absF ξ ^ (-u) * (absF ϖ ^ ((n : ℝ) * u)) ^ k := by
  have hpos := residueAbs_uniformizer_pos (ϖ := ϖ)
  have hτ : absF (tailRep (ϖ := ϖ) n ξ k) = absF ϖ ^ (-(k : ℤ) * n) * absF ξ := by
    rw [tailRep, Units.val_mul, map_mul, Units.val_pow_eq_pow_val, Units.val_zpow_eq_zpow_val,
      map_pow, map_zpow₀, zpow_mul]
    rfl
  have hx := (LocalField.residueNormalizedAbsoluteValue F).nonneg (ξ : F)
  rw [hτ, Real.mul_rpow (zpow_nonneg hpos.le _) hx, mul_comm, ← Real.rpow_intCast,
    ← Real.rpow_mul hpos.le, ← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
  push_cast
  congr 2
  ring

include hϖ in
private theorem lintegral_powerTailPiece (hn : (n : F) ≠ 0) (ξ : Fˣ) (k : ℕ) (u : ℝ) :
    ∫⁻ t in powerTailPiece (ϖ := ϖ) n ξ k, ENNReal.ofReal (absF t ^ (-1 - u)) ∂μF =
      ENNReal.ofReal (absF ξ ^ (-u) * (absF ϖ ^ ((n : ℝ) * u)) ^ k) *
        μF (unitPowerSet F n) := by
  have hn0 : n ≠ 0 := fun h => hn (h ▸ Nat.cast_zero)
  let τ := tailRep (ϖ := ϖ) n ξ k
  have hc : 0 < absF τ := (LocalField.residueNormalizedAbsoluteValue F).pos τ.ne_zero
  have hm := measurableSet_unitPowerSet (F := F) hn
  have hpiece : MeasurableSet (powerTailPiece (ϖ := ϖ) n ξ k) :=
    measurable_const_mul (τ⁻¹ : Fˣ).val hm
  have hconst : ∀ t ∈ powerTailPiece (ϖ := ϖ) n ξ k, absF t = absF τ := by
    intro t ht
    let t' := Units.mk0 t (ne_zero_of_mem_powerTailPiece hϖ hn0 ht)
    have hord := (mem_powerTailPiece_iff hϖ hn0 ξ t' k).mp ht
    change absF t' = absF τ
    rw [residueAbs_eq_zpow_ord hϖ t', residueAbs_eq_zpow_ord hϖ τ, hord.1, ord_tailRep]
  rw [setLIntegral_congr_fun hpiece (fun t ht => by rw [hconst t ht]), setLIntegral_const]
  change _ * μF ((fun t => (τ⁻¹ : Fˣ).val * t) ⁻¹' unitPowerSet F n) = _
  rw [measure_preimage_mul_left_residueAbs μF _ (τ⁻¹).ne_zero hm, ← mul_assoc]
  have hscalar : ((((BaseChange.residueAbsoluteNNReal F (τ⁻¹ : Fˣ).val)⁻¹ : ℝ≥0)) : ℝ≥0∞) =
      ENNReal.ofReal (absF τ) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    congr 1
    rw [NNReal.coe_inv]
    change (absF (τ⁻¹ : Fˣ).val)⁻¹ = absF τ
    rw [Units.val_inv_eq_inv_val, map_inv₀, inv_inv]
  rw [hscalar, ← ENNReal.ofReal_mul (Real.rpow_nonneg hc.le _),
    ← Real.rpow_add_one hc.ne', show -1 - u + 1 = -u by ring, abs_tailRep_rpow]

/-- The exact normalized mass in a single finite power class. -/
theorem kpFinitePowerTailMeasure_univ (hn : (n : F) ≠ 0) (ξ : Fˣ) {u : ℝ} (hu : 0 < u) :
    kpFinitePowerTailMeasure hϖ μF n ξ u univ =
      ENNReal.ofReal (absF ξ ^ (-u)) * μF (unitPowerSet F n) := by
  have hn0 : n ≠ 0 := fun h => hn (h ▸ Nat.cast_zero)
  have hr0 := residueAbs_uniformizer_pos (ϖ := ϖ)
  let r := absF ϖ ^ ((n : ℝ) * u)
  have hr : r < 1 := Real.rpow_lt_one hr0.le (residueAbs_uniformizer_lt_one hϖ)
    (mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hn0) hu)
  have hr' : ENNReal.ofReal r < 1 := (ENNReal.ofReal_lt_one).mpr hr
  have hsub0 : 1 - ENNReal.ofReal r ≠ 0 := (tsub_pos_of_lt hr').ne'
  have hsubTop : 1 - ENNReal.ofReal r ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  rw [kpFinitePowerTailMeasure, ite_eq_left hu, Measure.smul_apply, smul_eq_mul,
    Measure.map_apply measurable_inv MeasurableSet.univ, preimage_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, powerTail_eq_iUnion hϖ hn0]
  have hpiece (k : ℕ) : MeasurableSet (powerTailPiece (ϖ := ϖ) n ξ k) :=
    measurable_const_mul ((tailRep (ϖ := ϖ) n ξ k)⁻¹ : Fˣ).val
      (measurableSet_unitPowerSet hn)
  rw [lintegral_iUnion hpiece (pairwiseDisjoint_powerTailPiece hϖ hn0 ξ)]
  have hterm (k : ℕ) :
      ENNReal.ofReal (absF ξ ^ (-u) * (absF ϖ ^ ((n : ℝ) * u)) ^ k) =
        ENNReal.ofReal (absF ξ ^ (-u)) *
        (ENNReal.ofReal r) ^ k := by
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg
      ((LocalField.residueNormalizedAbsoluteValue F).nonneg _) _),
      ENNReal.ofReal_pow (Real.rpow_nonneg hr0.le _) k]
  simp_rw [lintegral_powerTailPiece hϖ μF hn ξ, hterm]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  let c := 1 - ENNReal.ofReal r
  change c * ((ENNReal.ofReal (absF ξ ^ (-u)) * c⁻¹) * μF (unitPowerSet F n)) = _
  calc
    _ = (c * c⁻¹) * (ENNReal.ofReal (absF ξ ^ (-u)) * μF (unitPowerSet F n)) := by ac_rfl
    _ = _ := by rw [ENNReal.mul_inv_cancel hsub0 hsubTop, one_mul]

omit [BorelSpace F] in
private theorem measure_unitPowerSet_ne_top (ϖ : Fˣ) : μF (unitPowerSet F n) ≠ ∞ := by
  have hsubset : unitPowerSet F n ⊆ uniformizerBall ϖ 0 := by
    rintro t ⟨ht, -⟩
    change valuation F t ≤ valuation F (ϖ : F) ^ (0 : ℤ)
    rw [ht, zpow_zero]
  exact ne_top_of_le_ne_top (isCompact_uniformizerBall (ϖ := ϖ) 0).measure_lt_top.ne
    (measure_mono hsubset)

theorem isFiniteMeasure_kpFinitePowerTailMeasure (hn : (n : F) ≠ 0) (ξ : Fˣ) (u : ℝ) :
    IsFiniteMeasure (kpFinitePowerTailMeasure hϖ μF n ξ u) := by
  refine ⟨?_⟩
  by_cases hu : 0 < u
  · rw [kpFinitePowerTailMeasure_univ hϖ μF hn ξ hu]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (measure_unitPowerSet_ne_top μF ϖ).lt_top
  · simp [kpFinitePowerTailMeasure, hu]

theorem tendsto_kpFinitePowerTailMeasure_univ (hn : (n : F) ≠ 0) (ξ : Fˣ) :
    Tendsto (fun u => (kpFinitePowerTailMeasure hϖ μF n ξ u).real univ)
      (𝓝[>] (0 : ℝ)) (𝓝 (μF.real (unitPowerSet F n))) := by
  have hx := (LocalField.residueNormalizedAbsoluteValue F).pos ξ.ne_zero
  have hcont : Continuous fun u : ℝ => absF ξ ^ (-u) * μF.real (unitPowerSet F n) :=
    ((Real.continuous_const_rpow hx.ne').comp continuous_neg).mul continuous_const
  have ht := (hcont.tendsto 0).mono_left
    (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  simp only [neg_zero, Real.rpow_zero, one_mul] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with u hu
  change 0 < u at hu
  simp only [measureReal_def, kpFinitePowerTailMeasure_univ hϖ μF hn ξ hu, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hx.le _)]

omit [μF.IsAddHaarMeasure] in
/-- Evaluation on a measurable set as the density integral over its inverse image. -/
theorem kpFinitePowerTailMeasure_apply (ξ : Fˣ) {u : ℝ} (hu : 0 < u)
    {U : Set F} (hU : MeasurableSet U) :
    kpFinitePowerTailMeasure hϖ μF n ξ u U =
      (1 - ENNReal.ofReal (absF ϖ ^ ((n : ℝ) * u))) *
        ∫⁻ t in Inv.inv ⁻¹' U ∩ kpFinitePowerTail hϖ n ξ,
          ENNReal.ofReal (absF t ^ (-1 - u)) ∂μF := by
  rw [kpFinitePowerTailMeasure, ite_eq_left hu, Measure.smul_apply, smul_eq_mul,
    Measure.map_apply measurable_inv hU, withDensity_apply _ (measurable_inv hU),
    Measure.restrict_restrict (measurable_inv hU)]

/-- In every open neighborhood of zero the normalized inverse tail has the
same limiting mass as it has on the whole field. -/
theorem tendsto_kpFinitePowerTailMeasure (hn : (n : F) ≠ 0) (ξ : Fˣ)
    {U : Set F} (hU : IsOpen U) (h0 : (0 : F) ∈ U) :
    Tendsto (fun u => (kpFinitePowerTailMeasure hϖ μF n ξ u).real U)
      (𝓝[>] (0 : ℝ)) (𝓝 (μF.real (unitPowerSet F n))) := by
  obtain ⟨N, hN⟩ := exists_ord_mem_of_mem_nhds_zero hϖ (hU.mem_nhds h0)
  have hn0 : n ≠ 0 := fun h => hn (h ▸ Nat.cast_zero)
  have hn1 : (1 : ℤ) ≤ n := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
  let k := (N + ord hϖ ξ).toNat
  let ζ := tailRep (ϖ := ϖ) n ξ k
  have hk : N + ord hϖ ξ ≤ (n : ℤ) * k :=
    (Int.self_le_toNat _).trans (le_mul_of_one_le_left (Int.natCast_nonneg k) hn1)
  have hζ := ord_tailRep hϖ (n := n) ξ k
  have hsub : kpFinitePowerTail hϖ n ζ ⊆ Inv.inv ⁻¹' U ∩ kpFinitePowerTail hϖ n ξ := by
    rintro t ⟨ht, w, rfl⟩
    let T := ζ * w ^ n
    have hord := (mem_kpFinitePowerTail hϖ ζ T).mp ⟨ht, w, rfl⟩
    refine ⟨?_, (mem_kpFinitePowerTail hϖ ξ T).mpr ⟨?_, ?_⟩⟩
    · change ((T : F)⁻¹ : F) ∈ U
      rw [← Units.val_inv_eq_inv_val]
      apply hN
      rw [ord_inv]
      change ord hϖ ζ = _ at hζ
      linarith [hord.1]
    · change ord hϖ ζ = _ at hζ
      exact hord.1.trans (hζ.trans_le (sub_le_self _ (by positivity)))
    · refine ⟨ϖ ^ (-(k : ℤ)) * w, congrArg Units.val ?_⟩
      dsimp only [T, ζ, tailRep]
      rw [mul_pow]
      ac_rfl
  refine (tendsto_kpFinitePowerTailMeasure_univ hϖ μF hn ζ).squeeze
    (tendsto_kpFinitePowerTailMeasure_univ hϖ μF hn ξ) ?_ ?_
  · intro u
    by_cases hu : 0 < u
    · let := isFiniteMeasure_kpFinitePowerTailMeasure hϖ μF hn ξ u
      change (kpFinitePowerTailMeasure hϖ μF n ζ u univ).toReal ≤
        (kpFinitePowerTailMeasure hϖ μF n ξ u U).toReal
      apply ENNReal.toReal_mono (measure_lt_top _ _).ne
      rw [kpFinitePowerTailMeasure_apply hϖ μF ζ hu MeasurableSet.univ,
        kpFinitePowerTailMeasure_apply hϖ μF ξ hu hU.measurableSet, preimage_univ, univ_inter]
      gcongr
    · simp [kpFinitePowerTailMeasure, hu]
  · intro u
    let := isFiniteMeasure_kpFinitePowerTailMeasure hϖ μF hn ξ u
    exact measureReal_mono (subset_univ _)

theorem isFiniteMeasure_kpFiniteEulerTailMeasure (hn : (n : F) ≠ 0) (ξ : Fˣ) (u : ℝ) :
    IsFiniteMeasure (kpFiniteEulerTailMeasure hϖ μF n ξ u) := by
  let := isFiniteMeasure_kpFinitePowerTailMeasure hϖ μF hn ξ u
  refine ⟨?_⟩
  rw [kpFiniteEulerTailMeasure, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

theorem tendsto_kpFiniteEulerTailMeasure (ξ : Fˣ) :
    KPFiniteEulerTailConcentrationStatement hϖ μF n ξ := by
  intro hn hμn hvol U hU h0
  have hbase := residueAbs_uniformizer_pos (ϖ := ϖ)
  have hbaseLt := residueAbs_uniformizer_lt_one hϖ
  have hcont : Continuous fun u : ℝ => 1 - absF ϖ ^ (1 + (n : ℝ) * u) :=
    continuous_const.sub ((Real.continuous_const_rpow hbase.ne').comp
      (continuous_const.add (continuous_const.mul continuous_id)))
  have hlimit : Tendsto (fun u : ℝ => (1 - absF ϖ ^ (1 + (n : ℝ) * u))⁻¹)
      (𝓝[>] (0 : ℝ)) (𝓝 ((1 - absF ϖ)⁻¹)) := by
    have ht := (hcont.tendsto 0).mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    simp only [mul_zero, add_zero, Real.rpow_one] at ht
    exact ht.inv₀ (sub_ne_zero.mpr hbaseLt.ne')
  have ht := hlimit.mul (tendsto_kpFinitePowerTailMeasure hϖ μF hn ξ hU h0)
  rw [measureReal_unitPowerSet hϖ μF hn hμn, hvol, mul_one, ← mul_div_assoc,
    ← mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr hbaseLt.ne'), one_mul] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with u hu
  change 0 < u at hu
  have hd : 0 ≤ (1 - absF ϖ ^ (1 + (n : ℝ) * u))⁻¹ :=
    inv_nonneg.mpr (sub_nonneg.mpr (Real.rpow_le_one hbase.le hbaseLt.le (by positivity)))
  simp only [measureReal_def, kpFiniteEulerTailMeasure, Measure.smul_apply, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hd]

end Langlands.KazhdanPatterson
