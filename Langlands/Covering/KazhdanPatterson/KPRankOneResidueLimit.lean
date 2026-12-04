import Langlands.HarmonicAnalysis.LinearHaarScaling
import Langlands.BaseChange.WeylHaarScaling
import Langlands.GaloisCohomology.Local.Arithmetic.Powers
import Langlands.Representation.Conductor.UnramifiedPrincipalSeries
import Langlands.Representation.Plancherel.FieldUnitsTopologyProof
import Langlands.Covering.KazhdanPatterson.KPLocalUnitPowerIndexProof
import Mathlib.Topology.Algebra.IsOpenUnits
import Langlands.Covering.KazhdanPatterson.KPSimpleIntertwiner

/-! # A residue limit for integrals with a power-scaling tail on a local field -/

noncomputable section

namespace Langlands.KazhdanPatterson

open MeasureTheory Filter _root_.Topology ValuativeRel
open GeneralLinear.Iwasawa (IsUniformizingElement)
open Conductor.UnramifiedPrincipalSeries (ord valuation_eq_pow_ord ord_mul ord_zpow ord_eq_zero_iff
  ord_uniformizer)

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {ϖ : Fˣ} (hϖ : IsUniformizingElement (valuation F) ϖ)

local notation "absF" => LocalField.residueNormalizedAbsoluteValue F

section Order

include hϖ in
/-- The normalized absolute value of a unit is `|ϖ|` to the power of its order. -/
theorem residueAbs_eq_zpow_ord (t : Fˣ) : absF t = absF ϖ ^ ord hϖ t := by
  have hpos := GeneralLinear.Iwasawa.valuation_pos (valuation F) ϖ
  set k := ord hϖ t
  let w : Fˣ := (ϖ ^ k)⁻¹ * t
  have hw : valuation F (w : F) = 1 := by
    simp only [w, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val, map_mul,
      map_inv₀, map_zpow₀, valuation_eq_pow_ord hϖ t]
    exact inv_mul_cancel₀ (zpow_ne_zero _ hpos.ne')
  have h1 : absF w = 1 :=
    LocalField.residueNormalizedAbsoluteValue_unit F w ((Valuation.mem_unitGroup_iff _ _ w).mpr hw)
  have ht : (t : F) = (ϖ : F) ^ k * w := by
    simp only [w, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val]
    rw [mul_inv_cancel_left₀ (zpow_ne_zero _ ϖ.ne_zero)]
  rw [ht, map_mul, h1, mul_one, map_zpow₀]

theorem residueAbs_uniformizer_pos : 0 < absF ϖ :=
  (LocalField.residueNormalizedAbsoluteValue F).pos ϖ.ne_zero

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
include hϖ in
theorem valuation_le_zpow_iff (t : Fˣ) (k : ℤ) :
    valuation F (t : F) ≤ valuation F (ϖ : F) ^ k ↔ k ≤ ord hϖ t := by
  rw [valuation_eq_pow_ord hϖ t]
  exact zpow_le_zpow_iff_right_of_lt_one₀ (GeneralLinear.Iwasawa.valuation_pos _ ϖ) hϖ.1

include hϖ in
/-- Every neighbourhood of zero contains the units of large order. -/
theorem exists_ord_mem_of_mem_nhds_zero {U : Set F} (hU : U ∈ 𝓝 (0 : F)) :
    ∃ N : ℤ, ∀ s : Fˣ, N ≤ ord hϖ s → (s : F) ∈ U := by
  obtain ⟨γ, hγ, hγU⟩ := (IsValuativeTopology.hasBasis_nhds_zero' F).mem_iff.mp hU
  obtain ⟨y, hy⟩ := valuation_surjective γ
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact hγ (by rw [← hy, map_zero])
  refine ⟨ord hϖ (Units.mk0 y hy0) + 1, fun s hs => hγU ?_⟩
  change valuation F (s : F) < γ
  rw [← hy, show y = ((Units.mk0 y hy0 : Fˣ) : F) from rfl, valuation_eq_pow_ord hϖ s,
    valuation_eq_pow_ord hϖ (Units.mk0 y hy0)]
  exact zpow_lt_zpow_right_of_lt_one₀ (GeneralLinear.Iwasawa.valuation_pos _ ϖ) hϖ.1 (by omega)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem ord_pow_nat (t : Fˣ) (k : ℕ) : ord hϖ (t ^ k) = k * ord hϖ t := by
  rw [← zpow_natCast, ord_zpow]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem ord_inv (t : Fˣ) : ord hϖ t⁻¹ = -ord hϖ t := by
  rw [← zpow_neg_one, ord_zpow, neg_one_mul]

include hϖ in
theorem residueAbs_eq_one_of_ord_eq_zero {w : Fˣ} (hw : ord hϖ w = 0) : absF w = 1 := by
  rw [residueAbs_eq_zpow_ord hϖ w, hw, zpow_zero]

end Order

section Sets

variable (ϖ) in
/-- The ball `ϖ^k 𝒪 = {t : v(t) ≤ v(ϖ)^k}`. -/
def uniformizerBall (k : ℤ) : Set F := {t | valuation F t ≤ valuation F (ϖ : F) ^ k}

include hϖ in
omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem units_mem_uniformizerBall_iff (t : Fˣ) (k : ℤ) :
    (t : F) ∈ uniformizerBall ϖ k ↔ k ≤ ord hϖ t :=
  valuation_le_zpow_iff hϖ t k

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem zero_mem_uniformizerBall (k : ℤ) : (0 : F) ∈ uniformizerBall ϖ k := by
  simp [uniformizerBall]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
include hϖ in
theorem uniformizerBall_anti {k l : ℤ} (hkl : k ≤ l) :
    uniformizerBall ϖ l ⊆ uniformizerBall ϖ k := fun t (ht : valuation F t ≤ _) =>
  show valuation F t ≤ _ from
    ht.trans (zpow_le_zpow_right_of_le_one₀ (GeneralLinear.Iwasawa.valuation_pos _ ϖ) hϖ.1.le hkl)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem uniformizerBall_zero : uniformizerBall ϖ 0 = (FML.ringOfIntegers F : Set F) := by
  ext t
  simp only [uniformizerBall, zpow_zero, Set.mem_ofPred_eq, SetLike.mem_coe,
    Valuation.mem_integer_iff]

theorem isCompact_uniformizerBall (k : ℤ) : IsCompact (uniformizerBall ϖ k) :=
  IsNonarchimedeanLocalField.isCompact_closedBall F _

theorem measurableSet_uniformizerBall [MeasurableSpace F] [BorelSpace F] (k : ℤ) :
    MeasurableSet (uniformizerBall ϖ k) :=
  HarmonicAnalysis.LinearHaarScaling.Internal.measurableSet_preimage_valuation
    (Set.Iic (valuation F (ϖ : F) ^ k))

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Multiplying by `ϖ^m` shifts the balls. -/
theorem mul_mem_uniformizerBall_iff (m k : ℤ) (t : F) :
    ((ϖ ^ m : Fˣ) : F) * t ∈ uniformizerBall ϖ k ↔ t ∈ uniformizerBall ϖ (k - m) := by
  simp only [uniformizerBall, Set.mem_ofPred_eq, map_mul, Units.val_zpow_eq_zpow_val, map_zpow₀]
  have hpos := GeneralLinear.Iwasawa.valuation_pos (valuation F) ϖ
  rw [zpow_sub₀ hpos.ne', le_div_iff₀ (zpow_pos hpos m), mul_comm]

variable (n : ℕ) in
/-- The class `ξ Fˣⁿ` of `ξ` modulo `n`-th powers, as a subset of `F`. -/
def powerClassSet (ξ : Fˣ) : Set F := {t | ∃ w : Fˣ, ((ξ * w ^ n : Fˣ) : F) = t}

theorem isOpen_powerClassSet {n : ℕ} (hn : (n : F) ≠ 0) (ξ : Fˣ) :
    IsOpen (powerClassSet n ξ) := by
  have h : powerClassSet n ξ =
      Units.val '' ((fun y : Fˣ => ξ⁻¹ * y) ⁻¹' ((powMonoidHom n : Fˣ →* Fˣ).range : Set Fˣ)) := by
    ext t
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨ξ * w ^ n, ⟨w, by simp⟩, rfl⟩
    · rintro ⟨y, ⟨w, hw⟩, rfl⟩
      refine ⟨w, ?_⟩
      change w ^ n = ξ⁻¹ * y at hw
      rw [hw, mul_inv_cancel_left]
  rw [h]
  exact (IsOpenUnits.isOpenEmbedding_unitsVal (M := F)).isOpenMap _
    ((GaloisCohomology.Local.isOpen_range_powMonoidHom hn).preimage
      (continuous_const.mul continuous_id))

variable (ϖ) in
/-- The shell `ϖ^a 𝒪 \ ϖ^(a+n) 𝒪`, whose nonzero elements are the units of order in
    `[a, a + n)`. -/
def residueShell (n : ℕ) (a : ℤ) : Set F := uniformizerBall ϖ a \ uniformizerBall ϖ (a + n)

variable (F) in
/-- The `n`-th powers of integral units, as a subset of `F`. -/
def unitPowerSet (n : ℕ) : Set F := {t | valuation F t = 1} ∩ powerClassSet n (1 : Fˣ)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem units_mem_residueShell_iff (n : ℕ) (a : ℤ) (t : Fˣ) :
    (t : F) ∈ residueShell ϖ n a ↔ a ≤ ord hϖ t ∧ ord hϖ t < a + n := by
  rw [residueShell, Set.mem_sdiff, units_mem_uniformizerBall_iff hϖ,
    units_mem_uniformizerBall_iff hϖ, not_le]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem ne_zero_of_mem_residueShell {n : ℕ} {a : ℤ} {t : F} (ht : t ∈ residueShell ϖ n a) :
    t ≠ 0 := by
  rintro rfl
  exact ht.2 (zero_mem_uniformizerBall _)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
include hϖ in
theorem mem_unitPowerSet_iff {n : ℕ} (hn0 : n ≠ 0) (t : F) :
    t ∈ unitPowerSet F n ↔ ∃ w : Fˣ, ord hϖ w = 0 ∧ ((w ^ n : Fˣ) : F) = t := by
  constructor
  · rintro ⟨ht, w, rfl⟩
    refine ⟨w, ?_, by rw [one_mul]⟩
    have h1 : ord hϖ (1 * w ^ n) = 0 := (ord_eq_zero_iff hϖ _).mpr ht
    rw [one_mul, ord_pow_nat] at h1
    exact (mul_eq_zero.mp h1).resolve_left (by exact_mod_cast hn0)
  · rintro ⟨w, hw, rfl⟩
    refine ⟨?_, w, by rw [one_mul]⟩
    exact (ord_eq_zero_iff hϖ _).mp (by rw [ord_pow_nat, hw, mul_zero])

/-- The exponent `j` with `ord ((ϖ^j)^n ξ) ∈ [a, a + n)`. -/
def shellExponent (n : ℕ) (a : ℤ) (ξ : Fˣ) : ℤ := -((ord hϖ ξ - a) / n)

/-- The representative `(ϖ^j)^n ξ` of the class of `ξ` modulo `n`-th powers whose order
    lies in `[a, a + n)`. -/
def shellRep (n : ℕ) (a : ℤ) (ξ : Fˣ) : Fˣ := (ϖ ^ shellExponent hϖ n a ξ) ^ n * ξ

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem ord_shellRep (n : ℕ) (a : ℤ) (ξ : Fˣ) :
    ord hϖ (shellRep hϖ n a ξ) = a + (ord hϖ ξ - a) % n := by
  rw [shellRep, ord_mul, ord_pow_nat, ord_zpow, ord_uniformizer, mul_one, shellExponent]
  have : (n : ℤ) * ((ord hϖ ξ - a) / n) + (ord hϖ ξ - a) % n = ord hϖ ξ - a :=
    Int.mul_ediv_add_emod _ _
  linear_combination (-1 : ℤ) * this

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem ord_shellRep_mem {n : ℕ} (hn0 : n ≠ 0) (a : ℤ) (ξ : Fˣ) :
    a ≤ ord hϖ (shellRep hϖ n a ξ) ∧ ord hϖ (shellRep hϖ n a ξ) < a + n := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  rw [ord_shellRep]
  have h1 := Int.emod_nonneg (ord hϖ ξ - a) hn'.ne'
  have h2 := Int.emod_lt_of_pos (ord hϖ ξ - a) hn'
  constructor <;> omega

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem shellRep_inv_mul (n : ℕ) (a : ℤ) (ξ w : Fˣ) :
    (shellRep hϖ n a ξ)⁻¹ * (ξ * w ^ n) = ((ϖ ^ shellExponent hϖ n a ξ)⁻¹ * w) ^ n := by
  rw [shellRep, mul_inv, mul_assoc, inv_mul_cancel_left, ← inv_pow, ← mul_pow]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- A piece of the shell in one class modulo `n`-th powers is a translate of the
    `n`-th powers of integral units. -/
theorem residueShell_inter_powerClassSet {n : ℕ} (hn0 : n ≠ 0) (a : ℤ) (ξ : Fˣ) :
    residueShell ϖ n a ∩ powerClassSet n ξ =
      (fun u => (((shellRep hϖ n a ξ)⁻¹ : Fˣ) : F) * u) ⁻¹' unitPowerSet F n := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  obtain ⟨hT1, hT2⟩ := ord_shellRep_mem hϖ hn0 a ξ
  ext u
  simp only [Set.mem_inter_iff, Set.mem_preimage]
  rw [mem_unitPowerSet_iff hϖ hn0]
  constructor
  · rintro ⟨hsh, w, rfl⟩
    rw [units_mem_residueShell_iff hϖ] at hsh
    have key := shellRep_inv_mul hϖ n a ξ w
    refine ⟨(ϖ ^ shellExponent hϖ n a ξ)⁻¹ * w, ?_, ?_⟩
    · have h1 : (n : ℤ) * ord hϖ ((ϖ ^ shellExponent hϖ n a ξ)⁻¹ * w) =
          ord hϖ (ξ * w ^ n) - ord hϖ (shellRep hϖ n a ξ) := by
        rw [← ord_pow_nat, ← key, ord_mul, ord_inv]
        ring
      have h2 : ord hϖ (ξ * w ^ n) - ord hϖ (shellRep hϖ n a ξ) = 0 :=
        Int.eq_zero_of_abs_lt_dvd ⟨_, h1.symm⟩ (by rw [abs_lt]; constructor <;> omega)
      rw [h2] at h1
      exact (mul_eq_zero.mp h1).resolve_left hn'.ne'
    · rw [← Units.val_mul, key]
  · rintro ⟨w, hw, hwu⟩
    have hu : u = ((shellRep hϖ n a ξ * w ^ n : Fˣ) : F) := by
      rw [Units.val_mul, hwu, Units.mul_inv_cancel_left]
    subst hu
    refine ⟨?_, ?_⟩
    · rw [units_mem_residueShell_iff hϖ, ord_mul, ord_pow_nat, hw, mul_zero, add_zero]
      exact ⟨hT1, hT2⟩
    · refine ⟨ϖ ^ shellExponent hϖ n a ξ * w, ?_⟩
      rw [shellRep, mul_pow]
      congr 1
      ac_rfl

end Sets

section Scaling

variable [MeasurableSpace F] [BorelSpace F] (μF : Measure F) [μF.IsAddHaarMeasure]

/-- Change of variables `t ↦ c t` for an additive Haar measure. -/
theorem integral_comp_mul_left_residueAbs (c : F) (hc : c ≠ 0) (φ : F → ℂ) :
    ∫ t, φ (c * t) ∂μF = ((absF c : ℝ) : ℂ)⁻¹ * ∫ t, φ t ∂μF := by
  have hcoe : (BaseChange.residueAbsoluteNNReal F c : ℝ) = absF c := rfl
  simpa only [NNReal.coe_inv, Complex.ofReal_inv, hcoe] using integral_mul_left_scaling μF φ hc

theorem integrable_comp_mul_left_residueAbs (c : F) (hc : c ≠ 0) {φ : F → ℂ}
    (hφ : Integrable φ μF) : Integrable (fun t => φ (c * t)) μF := by
  have h := BaseChange.map_mul_residueAbsolute F μF c hc
  have h3 : μF.map ⇑(MeasurableEquiv.mulLeft₀ c hc) =
      (BaseChange.residueAbsoluteNNReal F c)⁻¹ • μF := h
  have := (integrable_map_equiv (μ := μF) (MeasurableEquiv.mulLeft₀ c hc) φ).mp
    (by rw [h3]; exact hφ.smul_measure_nnreal)
  exact this

/-- Measure of the preimage under `t ↦ c t`. -/
theorem measure_preimage_mul_left_residueAbs (c : F) (hc : c ≠ 0) {E : Set F}
    (hE : MeasurableSet E) :
    μF ((fun t => c * t) ⁻¹' E) = ((BaseChange.residueAbsoluteNNReal F c)⁻¹ : NNReal) * μF E := by
  have h := BaseChange.map_mul_residueAbsolute F μF c hc
  rw [← Measure.map_apply (measurable_const_mul c) hE, h, Measure.smul_apply, ENNReal.smul_def,
    smul_eq_mul]

end Scaling

section ShellIntegral

variable [MeasurableSpace F] [BorelSpace F] (μF : Measure F) [μF.IsAddHaarMeasure]

theorem measurableSet_unitPowerSet {n : ℕ} (hn : (n : F) ≠ 0) :
    MeasurableSet (unitPowerSet F n) :=
  (HarmonicAnalysis.LinearHaarScaling.Internal.measurableSet_preimage_valuation {1}).inter
    (isOpen_powerClassSet hn 1).measurableSet

theorem measurableSet_residueShell (n : ℕ) (a : ℤ) : MeasurableSet (residueShell ϖ n a) :=
  (measurableSet_uniformizerBall a).diff (measurableSet_uniformizerBall _)

omit [BorelSpace F] in
theorem measure_residueShell_ne_top (n : ℕ) (a : ℤ) {E : Set F} (hE : E ⊆ residueShell ϖ n a) :
    μF E ≠ ⊤ :=
  (lt_of_le_of_lt (measure_mono (hE.trans Set.sdiff_subset))
    (isCompact_uniformizerBall a).measure_lt_top).ne

omit [MeasurableSpace F] [BorelSpace F] in
/-- The absolute value of the shell representative is compensated by the scaling law. -/
theorem residueAbs_shellRep_mul {n : ℕ} (G : Fˣ → ℂ)
    (hGs : ∀ w t : Fˣ, G (w ^ n * t) = ((absF w : ℂ) ^ n)⁻¹ * G t) (a : ℤ) (ξ : Fˣ) :
    (absF (shellRep hϖ n a ξ) : ℂ) * G (shellRep hϖ n a ξ) = (absF ξ : ℂ) * G ξ := by
  have h0 : (absF (ϖ ^ shellExponent hϖ n a ξ : Fˣ) : ℂ) ≠ 0 := by
    exact_mod_cast ((LocalField.residueNormalizedAbsoluteValue F).pos (Units.ne_zero _)).ne'
  rw [shellRep, hGs, Units.val_mul, map_mul, Units.val_pow_eq_pow_val, map_pow]
  push_cast
  field_simp

/-- The integral over a shell of a function which, on the shell, is a function of the
    order times a function with the `n`-th power scaling law, as a finite sum over
    representatives of the classes modulo `n`-th powers. -/
theorem integral_residueShell {n : ℕ} (hn : (n : F) ≠ 0) (R : Finset Fˣ)
    (hR : ∀ q : Fˣ ⧸ (powMonoidHom n : Fˣ →* Fˣ).range,
      ∃! ξ : Fˣ, ξ ∈ R ∧ (QuotientGroup.mk ξ : Fˣ ⧸ (powMonoidHom n : Fˣ →* Fˣ).range) = q)
    (G : Fˣ → ℂ) (hGs : ∀ w t : Fˣ, G (w ^ n * t) = ((absF w : ℂ) ^ n)⁻¹ * G t)
    (c : ℤ → ℂ) (a : ℤ) (φ : F → ℂ)
    (hφ : ∀ t : Fˣ, a ≤ ord hϖ t → ord hϖ t < a + n → φ t = c (ord hϖ t) * G t) :
    IntegrableOn φ (residueShell ϖ n a) μF ∧
      ∫ t in residueShell ϖ n a, φ t ∂μF = (μF.real (unitPowerSet F n) : ℂ) *
        ∑ ξ ∈ R, c (a + (ord hϖ ξ - a) % n) * ((absF ξ : ℂ) * G ξ) := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hn Nat.cast_zero
  let piece : Fˣ → Set F := fun ξ => residueShell ϖ n a ∩ powerClassSet n ξ
  have hpiece (ξ : Fˣ) : piece ξ =
      (fun u => (((shellRep hϖ n a ξ)⁻¹ : Fˣ) : F) * u) ⁻¹' unitPowerSet F n :=
    residueShell_inter_powerClassSet hϖ hn0 a ξ
  have hmeasPiece (ξ : Fˣ) : MeasurableSet (piece ξ) :=
    (measurableSet_residueShell n a).inter (isOpen_powerClassSet hn ξ).measurableSet
  have hcover : residueShell ϖ n a = ⋃ ξ ∈ R, piece ξ := by
    ext u
    simp only [Set.mem_iUnion, piece, Set.mem_inter_iff, exists_prop]
    constructor
    · intro hu
      obtain ⟨ξ, ⟨hξR, hξq⟩, -⟩ :=
        hR (QuotientGroup.mk (Units.mk0 u (ne_zero_of_mem_residueShell hu)))
      obtain ⟨w, hw⟩ := MonoidHom.mem_range.mp (QuotientGroup.eq.mp hξq)
      refine ⟨ξ, hξR, hu, w, ?_⟩
      rw [powMonoidHom_apply] at hw
      rw [hw, mul_inv_cancel_left, Units.val_mk0]
    · rintro ⟨ξ, -, hu, -⟩
      exact hu
  have hdisj : Set.Pairwise (R : Set Fˣ) (Function.onFun Disjoint piece) := by
    intro ξ hξ ξ' hξ' hne
    change Disjoint (piece ξ) (piece ξ')
    rw [Set.disjoint_left]
    rintro u ⟨-, w, rfl⟩ ⟨-, w', hw'⟩
    apply hne
    have h : ξ' * w' ^ n = ξ * w ^ n := Units.ext hw'
    have hq : (QuotientGroup.mk ξ : Fˣ ⧸ (powMonoidHom n : Fˣ →* Fˣ).range) =
        QuotientGroup.mk ξ' := by
      refine QuotientGroup.eq.mpr (MonoidHom.mem_range.mpr ⟨w * w'⁻¹, ?_⟩)
      rw [powMonoidHom_apply, mul_pow, inv_pow, eq_inv_mul_iff_mul_eq, ← mul_assoc, ← h,
        mul_inv_cancel_right]
    obtain ⟨ζ, -, huniq⟩ := hR (QuotientGroup.mk ξ)
    exact (huniq ξ ⟨hξ, rfl⟩).trans (huniq ξ' ⟨hξ', hq.symm⟩).symm
  have hconst (ξ : Fˣ) : Set.EqOn φ
      (fun _ => c (ord hϖ (shellRep hϖ n a ξ)) * G (shellRep hϖ n a ξ)) (piece ξ) := by
    intro u hu
    rw [hpiece, Set.mem_preimage, mem_unitPowerSet_iff hϖ hn0] at hu
    obtain ⟨w, hw, hwu⟩ := hu
    have hu : u = ((w ^ n * shellRep hϖ n a ξ : Fˣ) : F) := by
      rw [mul_comm, Units.val_mul, hwu, Units.mul_inv_cancel_left]
    have hord : ord hϖ (w ^ n * shellRep hϖ n a ξ) = ord hϖ (shellRep hϖ n a ξ) := by
      rw [ord_mul, ord_pow_nat, hw, mul_zero, zero_add]
    obtain ⟨hT1, hT2⟩ := ord_shellRep_mem hϖ hn0 a ξ
    rw [hu, hφ _ (hord ▸ hT1) (hord ▸ hT2), hord, hGs,
      residueAbs_eq_one_of_ord_eq_zero hϖ hw]
    simp
  have hfin (ξ : Fˣ) : μF (piece ξ) ≠ ⊤ :=
    measure_residueShell_ne_top μF n a Set.inter_subset_left
  have hintPiece (ξ : Fˣ) : IntegrableOn φ (piece ξ) μF :=
    (integrableOn_const (hfin ξ)).congr_fun (hconst ξ).symm (hmeasPiece ξ)
  have hmeasure (ξ : Fˣ) : μF.real (piece ξ) =
      absF (shellRep hϖ n a ξ) * μF.real (unitPowerSet F n) := by
    rw [hpiece, measureReal_def, measure_preimage_mul_left_residueAbs μF _ (Units.ne_zero _)
      (measurableSet_unitPowerSet hn), ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_inv,
      ← measureReal_def]
    congr 1
    change (absF (((shellRep hϖ n a ξ)⁻¹ : Fˣ) : F))⁻¹ = _
    rw [Units.val_inv_eq_inv_val, map_inv₀, inv_inv]
  refine ⟨?_, ?_⟩
  · rw [hcover]
    exact integrableOn_finset_iUnion.mpr fun ξ _ => hintPiece ξ
  rw [hcover, integral_biUnion_finset R (fun ξ _ => hmeasPiece ξ) hdisj
    (fun ξ _ => hintPiece ξ), Finset.mul_sum]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [setIntegral_congr_fun (hmeasPiece ξ) (hconst ξ), setIntegral_const, hmeasure,
    Complex.real_smul, ← residueAbs_shellRep_mul hϖ G hGs a ξ, ord_shellRep]
  push_cast
  ring

end ShellIntegral

section Limit

variable [MeasurableSpace F] [BorelSpace F] (μF : Measure F) [μF.IsAddHaarMeasure]

theorem zpow_le_half_zpow_add_one {r : ℝ} (hr : 1 / 2 ≤ r) (hr1 : r ≤ 1) (k : ℤ) :
    r ^ k ≤ (1 / 2 : ℝ) ^ k + 1 := by
  have hr0 : 0 < r := by linarith
  have hh : 0 ≤ (1 / 2 : ℝ) ^ k := by positivity
  rcases le_or_gt 0 k with hk | hk
  · linarith [zpow_le_one₀ hr0 hr1 hk]
  · have h1 : r ^ k ≤ (1 / 2 : ℝ) ^ k := by
      have e1 : r ^ k = r⁻¹ ^ (-k) := by rw [inv_zpow', neg_neg]
      have e2 : (1 / 2 : ℝ) ^ k = 2 ^ (-k) := by rw [one_div, inv_zpow']
      rw [e1, e2]
      exact zpow_le_zpow_left₀ (by omega) (inv_nonneg.mpr hr0.le)
        ((inv_le_comm₀ hr0 two_pos).mpr (by linarith))
    linarith

/-- The residue limit. Let `h₁` be continuous and let `e` be an integer exponent such that,
    in the region `ord t ≤ -N`, `e t = e₀ - ord t` and `h₁ t = G t` with `G` satisfying
    `G (w^n t) = |w|^{-n} G t`. If `r^{e t} h₁ t` is integrable for `1/2 ≤ r < 1`, then
    `(1 - rⁿ) ∫ r^{e t} h₁ t dt` tends, as `r → 1⁻`, to the measure of the `n`-th powers
    of integral units times `∑_ξ |ξ| G ξ` over representatives of `Fˣ / Fˣⁿ`. -/
theorem tendsto_residue_integral {n : ℕ} (hn : (n : F) ≠ 0) (R : Finset Fˣ)
    (hR : ∀ q : Fˣ ⧸ (powMonoidHom n : Fˣ →* Fˣ).range,
      ∃! ξ : Fˣ, ξ ∈ R ∧ (QuotientGroup.mk ξ : Fˣ ⧸ (powMonoidHom n : Fˣ →* Fˣ).range) = q)
    (h₁ : F → ℂ) (hh₁ : Continuous h₁) (e : F → ℤ) (G : Fˣ → ℂ) (N e₀ : ℤ)
    (he : ∀ t : Fˣ, ord hϖ t ≤ -N → e t = e₀ - ord hϖ t)
    (hG : ∀ t : Fˣ, ord hϖ t ≤ -N → h₁ t = G t)
    (hGs : ∀ w t : Fˣ, G (w ^ n * t) = ((absF w : ℂ) ^ n)⁻¹ * G t)
    (hint : ∀ r : ℝ, 1 / 2 ≤ r → r < 1 → Integrable (fun t => (r : ℂ) ^ e t * h₁ t) μF) :
    Tendsto (fun r : ℝ => (1 - (r : ℂ) ^ n) * ∫ t, (r : ℂ) ^ e t * h₁ t ∂μF) (𝓝[<] 1)
      (𝓝 ((μF.real (unitPowerSet F n) : ℂ) * ∑ ξ ∈ R, (absF ξ : ℂ) * G ξ)) := by
  set a : ℤ := 1 - N - n with ha
  set A := uniformizerBall ϖ (a + n) with hA
  have hAmeas : MeasurableSet A := measurableSet_uniformizerBall _
  have hshell (r : ℝ) :
      ∫ t in residueShell ϖ n a, (r : ℂ) ^ e t * h₁ t ∂μF = (μF.real (unitPowerSet F n) : ℂ) *
        ∑ ξ ∈ R, (r : ℂ) ^ (e₀ - (a + (ord hϖ ξ - a) % n)) * ((absF ξ : ℂ) * G ξ) :=
    (integral_residueShell hϖ μF hn R hR G hGs (fun k => (r : ℂ) ^ (e₀ - k)) a _
      (fun t _ h2 => by rw [he t (by omega), hG t (by omega)])).2
  have hdecomp (r : ℝ) (hr0 : 1 / 2 ≤ r) (hr1 : r < 1) :
      (1 - (r : ℂ) ^ n) * ∫ t, (r : ℂ) ^ e t * h₁ t ∂μF =
        (1 - (r : ℂ) ^ n) * ∫ t in A, (r : ℂ) ^ e t * h₁ t ∂μF +
          ∫ t in residueShell ϖ n a, (r : ℂ) ^ e t * h₁ t ∂μF := by
    set h := fun t => (r : ℂ) ^ e t * h₁ t with hh
    have hI : Integrable h μF := hint r hr0 hr1
    have hsub : A ⊆ uniformizerBall ϖ a := uniformizerBall_anti hϖ (by omega)
    have hB : Aᶜ = residueShell ϖ n a ∪ (uniformizerBall ϖ a)ᶜ := by
      ext t
      simp only [residueShell, Set.mem_compl_iff, Set.mem_union, Set.mem_sdiff, ← hA]
      have := @hsub t
      tauto
    have hdisjB : Disjoint (residueShell ϖ n a) (uniformizerBall ϖ a)ᶜ :=
      Set.disjoint_left.mpr fun t ht ht' => ht' ht.1
    have h1 : ∫ t, h t ∂μF = ∫ t in A, h t ∂μF + ∫ t in Aᶜ, h t ∂μF :=
      (integral_add_compl hAmeas hI).symm
    have h2 : ∫ t in Aᶜ, h t ∂μF =
        ∫ t in residueShell ϖ n a, h t ∂μF + ∫ t in (uniformizerBall ϖ a)ᶜ, h t ∂μF := by
      rw [hB]
      exact setIntegral_union hdisjB (measurableSet_uniformizerBall a).compl hI.integrableOn
        hI.integrableOn
    -- scaling by `ϖ^{-n}` maps the complement of `A` onto the complement of the larger ball
    have hpos : (0 : ℝ) < absF ϖ := residueAbs_uniformizer_pos
    set c : F := ((ϖ ^ (-(n : ℤ)) : Fˣ) : F) with hc
    have hc0 : c ≠ 0 := Units.ne_zero _
    have hcabs : ((absF c : ℝ) : ℂ)⁻¹ = (absF ϖ : ℂ) ^ n := by
      rw [hc, Units.val_zpow_eq_zpow_val, map_zpow₀, zpow_neg, zpow_natCast, Complex.ofReal_inv,
        inv_inv, Complex.ofReal_pow]
    have hpt : (fun t => (uniformizerBall ϖ a)ᶜ.indicator h (c * t)) =
        Aᶜ.indicator (fun t => ((r : ℂ) ^ n * (absF ϖ : ℂ) ^ n) * h t) := by
      funext t
      have hmem : c * t ∈ (uniformizerBall ϖ a)ᶜ ↔ t ∈ Aᶜ := by
        rw [Set.mem_compl_iff, Set.mem_compl_iff, hc, mul_mem_uniformizerBall_iff, hA, sub_neg_eq_add]
      by_cases ht : t ∈ Aᶜ
      · rw [Set.indicator_of_mem (hmem.mpr ht), Set.indicator_of_mem ht]
        have ht0 : t ≠ 0 := fun h0 => ht (h0 ▸ zero_mem_uniformizerBall _)
        set U := Units.mk0 t ht0 with hU
        have hUord : ord hϖ U ≤ -N := by
          have := (units_mem_uniformizerBall_iff hϖ U (a + n)).not.mp ht
          omega
        have hcU : c * t = ((ϖ⁻¹ ^ n * U : Fˣ) : F) := by
          rw [hc, Units.val_mul, Units.val_mk0, zpow_neg, zpow_natCast, inv_pow]
        have hVord : ord hϖ (ϖ⁻¹ ^ n * U) ≤ -N := by
          rw [ord_mul, ord_pow_nat, ord_inv, ord_uniformizer]
          omega
        have hVe : ord hϖ (ϖ⁻¹ ^ n * U) = -n + ord hϖ U := by
          rw [ord_mul, ord_pow_nat, ord_inv, ord_uniformizer]
          ring
        have hr0' : (r : ℂ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by linarith)
        have hϖ0 : (absF ϖ : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
        simp only [hh]
        rw [hcU, he _ hVord, hG _ hVord, hGs, show t = (U : F) from rfl, he U hUord,
          hG U hUord, hVe, Units.val_inv_eq_inv_val, map_inv₀,
          show e₀ - (-(n : ℤ) + ord hϖ U) = (n : ℤ) + (e₀ - ord hϖ U) by ring,
          zpow_add₀ hr0', zpow_natCast]
        push_cast
        field_simp
        rw [div_pow, one_pow]
        field_simp
      · rw [Set.indicator_of_notMem (fun h' => ht (hmem.mp h')), Set.indicator_of_notMem ht]
    have h3 : ∫ t in (uniformizerBall ϖ a)ᶜ, h t ∂μF = (r : ℂ) ^ n * ∫ t in Aᶜ, h t ∂μF := by
      have key := integral_comp_mul_left_residueAbs μF c hc0 ((uniformizerBall ϖ a)ᶜ.indicator h)
      rw [hpt, integral_indicator hAmeas.compl, integral_indicator
        (measurableSet_uniformizerBall a).compl, hcabs, integral_const_mul] at key
      have hϖ0 : (absF ϖ : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast hpos.ne')
      apply mul_left_cancel₀ hϖ0
      rw [← key]
      ring
    simp only [hh] at h1 h2 h3 ⊢
    linear_combination (1 - (r : ℂ) ^ n) * h1 + h2 + h3
  have hev : (fun r : ℝ => (1 - (r : ℂ) ^ n) * ∫ t in A, (r : ℂ) ^ e t * h₁ t ∂μF +
        (μF.real (unitPowerSet F n) : ℂ) *
          ∑ ξ ∈ R, (r : ℂ) ^ (e₀ - (a + (ord hϖ ξ - a) % n)) * ((absF ξ : ℂ) * G ξ)) =ᶠ[𝓝[<] 1]
      (fun r : ℝ => (1 - (r : ℂ) ^ n) * ∫ t, (r : ℂ) ^ e t * h₁ t ∂μF) := by
    filter_upwards [Ioo_mem_nhdsLT (show (1 / 2 : ℝ) < 1 by norm_num)] with r hr
    rw [hdecomp r hr.1.le hr.2, hshell r]
  refine Tendsto.congr' hev ?_
  rw [← zero_add ((μF.real (unitPowerSet F n) : ℂ) * ∑ ξ ∈ R, (absF ξ : ℂ) * G ξ)]
  refine Tendsto.add ?_ ?_
  · refine Tendsto.zero_mul_isBoundedUnder_le ?_ ?_
    · have hcont : Continuous fun r : ℝ => 1 - (r : ℂ) ^ n :=
        continuous_const.sub (Complex.continuous_ofReal.pow n)
      have := (hcont.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
      simpa using this
    · have hbound : Integrable
          (fun t => ‖((1 / 2 : ℝ) : ℂ) ^ e t * h₁ t‖ + ‖h₁ t‖) (μF.restrict A) :=
        ((hint (1 / 2) le_rfl (by norm_num)).integrableOn.norm).add
          (hh₁.continuousOn.integrableOn_compact (isCompact_uniformizerBall _)).norm
      refine isBoundedUnder_of_eventually_le (a := ∫ t in A,
        (‖((1 / 2 : ℝ) : ℂ) ^ e t * h₁ t‖ + ‖h₁ t‖) ∂μF) ?_
      filter_upwards [Ioo_mem_nhdsLT (show (1 / 2 : ℝ) < 1 by norm_num)] with r hr
      refine norm_integral_le_of_norm_le hbound (Eventually.of_forall fun t => ?_)
      have hr0 : 0 ≤ r := by linarith [hr.1]
      rw [norm_mul, norm_mul, norm_zpow, norm_zpow, Complex.norm_of_nonneg hr0,
        Complex.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have hle := zpow_le_half_zpow_add_one hr.1.le hr.2.le (e t)
      have := norm_nonneg (h₁ t)
      nlinarith
  · refine tendsto_const_nhds.mul (tendsto_finsetSum _ fun ξ _ => ?_)
    have hc : ContinuousAt (fun r : ℝ => (r : ℂ) ^ (e₀ - (a + (ord hϖ ξ - a) % n))) 1 :=
      (continuousAt_zpow₀ _ _ (Or.inl (by norm_num))).comp Complex.continuous_ofReal.continuousAt
    have := (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))).mul_const
      ((absF ξ : ℂ) * G ξ)
    simpa using this

end Limit

section Mass

variable [MeasurableSpace F] [BorelSpace F] (μF : Measure F) [μF.IsAddHaarMeasure]

theorem measureReal_uniformizerBall (b : ℤ) :
    μF.real (uniformizerBall ϖ b) = absF ϖ ^ b * μF.real (uniformizerBall ϖ 0) := by
  have hpre : uniformizerBall ϖ b =
      (fun t => ((ϖ ^ (-b) : Fˣ) : F) * t) ⁻¹' uniformizerBall ϖ 0 := by
    ext t
    rw [Set.mem_preimage, mul_mem_uniformizerBall_iff, zero_sub, neg_neg]
  rw [hpre, measureReal_def, measure_preimage_mul_left_residueAbs μF _ (Units.ne_zero _)
    (measurableSet_uniformizerBall 0), ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_inv,
    ← measureReal_def]
  congr 1
  change (absF ((ϖ ^ (-b) : Fˣ) : F))⁻¹ = _
  rw [Units.val_zpow_eq_zpow_val, map_zpow₀, zpow_neg, inv_inv]

include hϖ in
theorem integral_inv_residueAbs_sphere (c : ℤ) :
    IntegrableOn (fun t => ((absF t : ℝ) : ℂ)⁻¹) (residueShell ϖ 1 c) μF ∧
      ∫ t in residueShell ϖ 1 c, ((absF t : ℝ) : ℂ)⁻¹ ∂μF =
        (((1 - absF ϖ) * μF.real (uniformizerBall ϖ 0) : ℝ) : ℂ) := by
  have hconst : Set.EqOn (fun t => ((absF t : ℝ) : ℂ)⁻¹) (fun _ => ((absF ϖ ^ c : ℝ) : ℂ)⁻¹)
      (residueShell ϖ 1 c) := by
    intro t ht
    have ht0 := ne_zero_of_mem_residueShell ht
    have hord := (units_mem_residueShell_iff hϖ 1 c (Units.mk0 t ht0)).mp ht
    have hc : ord hϖ (Units.mk0 t ht0) = c := by
      push_cast at hord
      omega
    have habs := residueAbs_eq_zpow_ord hϖ (Units.mk0 t ht0)
    rw [Units.val_mk0, hc] at habs
    simp only [habs]
  have hmeas : MeasurableSet (residueShell ϖ 1 c) := measurableSet_residueShell 1 c
  refine ⟨(integrableOn_const (measure_residueShell_ne_top μF 1 c subset_rfl)).congr_fun
    hconst.symm hmeas, ?_⟩
  have hpos : (0 : ℝ) < absF ϖ := residueAbs_uniformizer_pos
  rw [setIntegral_congr_fun hmeas hconst, setIntegral_const, residueShell,
    measureReal_sdiff (uniformizerBall_anti hϖ (by omega)) (measurableSet_uniformizerBall _)
      (isCompact_uniformizerBall c).measure_lt_top.ne,
    measureReal_uniformizerBall μF c, measureReal_uniformizerBall μF (c + (1 : ℕ)),
    Complex.real_smul, Nat.cast_one, zpow_add_one₀ hpos.ne']
  have : absF ϖ ^ c ≠ 0 := zpow_ne_zero _ hpos.ne'
  push_cast
  field_simp

include hϖ in
theorem integral_inv_residueAbs_residueShell (a : ℤ) (k : ℕ) :
    IntegrableOn (fun t => ((absF t : ℝ) : ℂ)⁻¹) (residueShell ϖ k a) μF ∧
      ∫ t in residueShell ϖ k a, ((absF t : ℝ) : ℂ)⁻¹ ∂μF =
        ((k * ((1 - absF ϖ) * μF.real (uniformizerBall ϖ 0)) : ℝ) : ℂ) := by
  induction k with
  | zero => simp [residueShell]
  | succ k ih =>
    have hsplit : residueShell ϖ (k + 1) a = residueShell ϖ k a ∪ residueShell ϖ 1 (a + k) := by
      have h1 := uniformizerBall_anti hϖ (show a ≤ a + k by omega)
      have h2 := uniformizerBall_anti hϖ (show a + k ≤ a + k + 1 by omega)
      ext t
      simp only [residueShell, Set.mem_union, Set.mem_sdiff, Nat.cast_succ, Nat.cast_zero,
        zero_add, ← add_assoc]
      have := @h1 t
      have := @h2 t
      tauto
    have hdisj : Disjoint (residueShell ϖ k a) (residueShell ϖ 1 (a + k)) :=
      Set.disjoint_left.mpr fun t ht ht' => ht.2 ht'.1
    obtain ⟨hi1, he1⟩ := integral_inv_residueAbs_sphere hϖ μF (a + k)
    rw [hsplit]
    refine ⟨ih.1.union hi1, ?_⟩
    rw [setIntegral_union hdisj (measurableSet_residueShell _ _) ih.1 hi1, ih.2, he1]
    push_cast
    ring

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F]
  [BorelSpace F] in
/-- A finite set of representatives of `Fˣ / Fˣⁿ` has the index as its cardinality. -/
theorem card_eq_index_of_representatives {n : ℕ} (R : Finset Fˣ)
    (hR : ∀ q : Fˣ ⧸ (powMonoidHom n : Fˣ →* Fˣ).range,
      ∃! ξ : Fˣ, ξ ∈ R ∧ (QuotientGroup.mk ξ : Fˣ ⧸ (powMonoidHom n : Fˣ →* Fˣ).range) = q) :
    R.card = (powMonoidHom n : Fˣ →* Fˣ).range.index := by
  rw [← Nat.card_eq_finsetCard, Subgroup.index]
  refine Nat.card_congr (Equiv.ofBijective (fun ξ : R => (QuotientGroup.mk ξ.1 :
    Fˣ ⧸ (powMonoidHom n : Fˣ →* Fˣ).range)) ⟨?_, ?_⟩)
  · intro ξ ξ' h
    obtain ⟨ζ, -, huniq⟩ := hR (QuotientGroup.mk ξ.1)
    exact Subtype.ext ((huniq ξ.1 ⟨ξ.2, rfl⟩).trans (huniq ξ'.1 ⟨ξ'.2, h.symm⟩).symm)
  · intro q
    obtain ⟨ξ, ⟨hξ, hq⟩, -⟩ := hR q
    exact ⟨⟨ξ, hξ⟩, hq⟩

include hϖ in
/-- The measure of the `n`-th powers of integral units times the number of classes
    modulo `n`-th powers is `n (1 - |ϖ|) μ(𝒪)`. -/
theorem measureReal_unitPowerSet_mul_card {n : ℕ} (hn : (n : F) ≠ 0) (R : Finset Fˣ)
    (hR : ∀ q : Fˣ ⧸ (powMonoidHom n : Fˣ →* Fˣ).range,
      ∃! ξ : Fˣ, ξ ∈ R ∧ (QuotientGroup.mk ξ : Fˣ ⧸ (powMonoidHom n : Fˣ →* Fˣ).range) = q) :
    μF.real (unitPowerSet F n) * R.card = n * ((1 - absF ϖ) * μF.real (uniformizerBall ϖ 0)) := by
  have hGs : ∀ w t : Fˣ, ((absF ((w ^ n * t : Fˣ) : F) : ℝ) : ℂ)⁻¹ =
      ((absF w : ℂ) ^ n)⁻¹ * ((absF t : ℝ) : ℂ)⁻¹ := by
    intro w t
    rw [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow]
    push_cast
    rw [mul_inv]
  have h := (integral_residueShell hϖ μF hn R hR (fun t => ((absF t : ℝ) : ℂ)⁻¹) hGs
    (fun _ => 1) 0 (fun t => ((absF t : ℝ) : ℂ)⁻¹) (fun t _ _ => by rw [one_mul])).2
  rw [(integral_inv_residueAbs_residueShell hϖ μF 0 n).2] at h
  have hsum : ∑ ξ ∈ R, (1 : ℂ) * (((absF ξ : ℝ) : ℂ) * ((absF ξ : ℝ) : ℂ)⁻¹) = R.card := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    have : ((absF ξ : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast ((LocalField.residueNormalizedAbsoluteValue F).pos (Units.ne_zero ξ)).ne'
    rw [one_mul, mul_inv_cancel₀ this]
  rw [hsum] at h
  exact_mod_cast h.symm

include hϖ in
/-- The measure of the `n`-th powers of integral units: `μ(𝒪^{×n}) = (1 - |ϖ|) μ(𝒪) |n| / n`
    when `F` contains `n` distinct `n`-th roots of unity. -/
theorem measureReal_unitPowerSet {n : ℕ} (hn : (n : F) ≠ 0)
    (hμn : Nat.card (rootsOfUnity n F) = n) :
    μF.real (unitPowerSet F n) =
      (1 - absF ϖ) * μF.real (FML.ringOfIntegers F : Set F) * absF (n : F) / n := by
  classical
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hn Nat.cast_zero
  have hidx := (kpLocalUnitPowerIndex F n hn).2.2.2
  have hfin := (kpLocalUnitPowerIndex F n hn).2.1
  let Q := Fˣ ⧸ (powMonoidHom n : Fˣ →* Fˣ).range
  have : Finite Q := Subgroup.finite_quotient_of_finiteIndex
  let : Fintype Q := Fintype.ofFinite Q
  let R : Finset Fˣ := Finset.univ.image fun q : Q => q.out
  have hR : ∀ q : Q, ∃! ξ : Fˣ, ξ ∈ R ∧ (QuotientGroup.mk ξ : Q) = q := by
    intro q
    refine ⟨q.out, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ q), QuotientGroup.out_eq' q⟩, ?_⟩
    rintro ξ ⟨hξ, rfl⟩
    obtain ⟨q', -, rfl⟩ := Finset.mem_image.mp hξ
    rw [QuotientGroup.out_eq']
  have hmul := measureReal_unitPowerSet_mul_card hϖ μF hn R hR
  rw [card_eq_index_of_representatives R hR, hidx, hμn, uniformizerBall_zero] at hmul
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hapos : 0 < absF (n : F) := (LocalField.residueNormalizedAbsoluteValue F).pos hn
  field_simp at hmul ⊢
  linear_combination hmul

end Mass

end Langlands.KazhdanPatterson
