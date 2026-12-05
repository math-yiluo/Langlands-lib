import Langlands.Covering.KazhdanPatterson.KPRankOneTateIntegrals
import Langlands.HarmonicAnalysis.Bicharacter.SelfDual
import Langlands.Representation.Plancherel.SplitTorusCompactUnits
import Langlands.Representation.Conductor.RankOneMultiplicativeConductor

/-! # Measures of the power-congruence sets of the rank-one composite -/

noncomputable section

namespace Langlands.KazhdanPatterson

open MeasureTheory
open GeneralLinear.Iwasawa (IsUniformizingElement)
open Conductor.UnramifiedPrincipalSeries (ord valuation_eq_pow_ord ord_mul ord_zpow ord_eq_zero_iff
  ord_uniformizer)

universe u

section Sets

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {ϖ : Fˣ} (hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ) {n : ℕ}

local notation "𝒱" => ValuativeRel.valuation F

variable (ϖ) in
/-- The congruence set `ζ + ϖ^i 𝒪`. -/
def kpCongruenceSet (ζ : F) (i : ℕ) : Set F := {y | 𝒱 (y - ζ) ≤ 𝒱 (ϖ : F) ^ i}

variable (ϖ n) in
/-- The elements whose `n`-th power lies in `1 + ϖ^i 𝒪`. -/
def kpRootCongruenceSet (i : ℕ) : Set F := {y | 𝒱 (y ^ n - 1) ≤ 𝒱 (ϖ : F) ^ i}

include hϖ in
omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- An element of `1 + ϖ^i 𝒪`, `i ≥ 1`, is a unit. -/
theorem valuation_eq_one_of_sub_one_le {i : ℕ} (hi : 1 ≤ i) {x : F}
    (hx : 𝒱 (x - 1) ≤ 𝒱 (ϖ : F) ^ i) : 𝒱 x = 1 := by
  have hlt : 𝒱 (ϖ : F) ^ i < 1 := pow_lt_one₀ zero_le hϖ.1 (by omega)
  have e : x = (x - 1) + 1 := by ring
  rw [e, Valuation.map_add_eq_of_lt_right _ (by rw [map_one]; exact hx.trans_lt hlt), map_one]

include hϖ in
omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- An element of `ζ + ϖ^i 𝒪`, `i ≥ 1`, `ζ` a unit, is a unit. -/
theorem valuation_eq_one_of_mem_kpCongruenceSet {i : ℕ} (hi : 1 ≤ i) {ζ x : F} (hζ : 𝒱 ζ = 1)
    (hx : x ∈ kpCongruenceSet ϖ ζ i) : 𝒱 x = 1 := by
  have hlt : 𝒱 (ϖ : F) ^ i < 1 := pow_lt_one₀ zero_le hϖ.1 (by omega)
  have e : x = (x - ζ) + ζ := by ring
  rw [e, Valuation.map_add_eq_of_lt_right _ (by rw [hζ]; exact (hx : _ ≤ _).trans_lt hlt), hζ]

include hϖ in
omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- An element whose `n`-th power lies in `1 + ϖ^i 𝒪`, `i ≥ 1`, is a unit. -/
theorem valuation_eq_one_of_mem_kpRootCongruenceSet (hn0 : n ≠ 0) {i : ℕ} (hi : 1 ≤ i) {y : F}
    (hy : y ∈ kpRootCongruenceSet ϖ n i) : 𝒱 y = 1 := by
  have h := valuation_eq_one_of_sub_one_le hϖ hi hy
  rw [map_pow] at h
  exact (pow_eq_one_iff.mp h).resolve_right hn0

include hϖ in
/-- The principal-unit filtration of the ambient local-field data in terms of the valuation. -/
theorem mem_principalUnits_ofInstances_iff (j : ℕ) (u : Fˣ) :
    u ∈ (LocalFieldData.ofInstances F).principalUnits j ↔
      𝒱 (u : F) = 1 ∧ 𝒱 ((u : F) - 1) ≤ 𝒱 (ϖ : F) ^ j := by
  let e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F
  rw [LocalFieldData.mem_principalUnits, AllField.RankinSelberg.discreteValuation_ofInstances,
    AllField.RankinSelberg.discreteValuation_ofInstances]
  have h1 : e (𝒱 (ϖ : F)) = WithZero.exp (-1) :=
    AllField.RankinSelberg.discreteValuation_of_isUniformizingElement hϖ
  have hp : e (𝒱 (ϖ : F) ^ (j : ℤ)) = WithZero.exp (-(j : ℤ)) := by
    rw [map_zpow₀, h1, ← WithZero.exp_zsmul]
    simp
  change e (𝒱 (u : F)) = 1 ∧ e (𝒱 ((u : F) - 1)) ≤ WithZero.exp (-(j : ℤ)) ↔ _
  rw [← hp, e.strictMono.le_iff_le, ← map_one e, zpow_natCast]
  exact and_congr ⟨fun h => e.injective h, congrArg e⟩ Iff.rfl

variable (n) in
/-- The units whose `n`-th power is a principal unit of level `i`. -/
def kpRootLevelSubgroup (i : ℕ) : Subgroup Fˣ :=
  ((LocalFieldData.ofInstances F).principalUnits i).comap (powMonoidHom n)

include hϖ in
theorem mem_kpRootLevelSubgroup_iff (hn0 : n ≠ 0) {i : ℕ} (hi : 1 ≤ i) (y : Fˣ) :
    y ∈ kpRootLevelSubgroup n i ↔ (y : F) ∈ kpRootCongruenceSet ϖ n i := by
  rw [kpRootLevelSubgroup, Subgroup.mem_comap, powMonoidHom_apply,
    mem_principalUnits_ofInstances_iff hϖ, Units.val_pow_eq_pow_val]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rw [map_pow, valuation_eq_one_of_mem_kpRootCongruenceSet hϖ hn0 hi h, one_pow]

include hϖ in
/-- The `n`-th roots of unity lie in every root-level subgroup. -/
theorem mem_kpRootLevelSubgroup_of_pow_eq_one (hn0 : n ≠ 0) {i : ℕ} (hi : 1 ≤ i) {ζ : Fˣ}
    (hζ : ζ ^ n = 1) : ζ ∈ kpRootLevelSubgroup n i := by
  rw [mem_kpRootLevelSubgroup_iff hϖ hn0 hi]
  simp only [kpRootCongruenceSet, Set.mem_ofPred_eq]
  rw [← Units.val_pow_eq_pow_val, hζ, Units.val_one, sub_self, map_zero]
  exact zero_le

include hϖ in
/-- The root-level subgroup is open. -/
theorem isOpen_kpRootLevelSubgroup (hn0 : n ≠ 0) {i : ℕ} (hi : 1 ≤ i) :
    IsOpen (kpRootLevelSubgroup (F := F) n i : Set Fˣ) := by
  have h : (kpRootLevelSubgroup (F := F) n i : Set Fˣ) = Units.val ⁻¹' ((fun x : F => x ^ n - 1) ⁻¹'
      {x : F | 𝒱 x ≤ 𝒱 (((ϖ ^ i : Fˣ)) : F)}) := by
    ext y
    simp only [SetLike.mem_coe, Set.mem_preimage, Set.mem_ofPred_eq]
    rw [mem_kpRootLevelSubgroup_iff hϖ hn0 hi, Units.val_pow_eq_pow_val, map_pow]
    rfl
  rw [h]
  exact ((HarmonicAnalysis.isOpen_setOf_valuation_le (ϖ ^ i)).preimage
    ((continuous_pow n).sub continuous_const)).preimage Units.continuous_val

include hϖ in
/-- The root-level subgroup has finite index in the units of the valuation ring. -/
theorem finite_quotient_kpRootLevelSubgroup (hn0 : n ≠ 0) {i : ℕ} (hi : 1 ≤ i) :
    Finite (FML.unitGroup F ⧸ (kpRootLevelSubgroup n i).subgroupOf (FML.unitGroup F)) := by
  have : CompactSpace (FML.unitGroup F) :=
    isCompact_iff_compactSpace.mp (Plancherel.SplitTorus.isCompact_fieldUnitGroup F)
  apply Subgroup.quotient_finite_of_isOpen
  rw [Subgroup.coe_subgroupOf]
  exact (isOpen_kpRootLevelSubgroup hϖ hn0 hi).preimage continuous_subtype_val

end Sets

section Index

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {ϖ : Fˣ} (hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ) {n : ℕ}
  [MeasurableSpace F] [BorelSpace F] (μF : Measure F) [μF.IsAddHaarMeasure]

local notation "𝒱" => ValuativeRel.valuation F
local notation "absF" => LocalField.residueNormalizedAbsoluteValue F

/-- Multiplication by a unit of valuation one preserves the Haar measure. -/
theorem measure_preimage_mul_left_of_valuation_eq_one {c : F} (hc : 𝒱 c = 1) {E : Set F}
    (hE : MeasurableSet E) : μF ((fun x => c * x) ⁻¹' E) = μF E := by
  have hc0 : c ≠ 0 := fun h => by rw [h, map_zero] at hc; exact zero_ne_one hc
  rw [measure_preimage_mul_left_residueAbs μF c hc0 hE]
  have h1 : BaseChange.residueAbsoluteNNReal F c = 1 := by
    apply NNReal.eq
    change absF c = 1
    exact LocalField.residueNormalizedAbsoluteValue_unit F (Units.mk0 c hc0)
      ((Valuation.mem_unitGroup_iff _ _ _).mpr hc)
  rw [h1, inv_one, ENNReal.coe_one, one_mul]

/-- Pairwise disjoint translates of a set by units of valuation one, indexed by a finite set. -/
theorem measureReal_biUnion_translates {ι : Type*} (s : Finset ι) (g : ι → Fˣ)
    (hg : ∀ i ∈ s, 𝒱 (g i : F) = 1) {E : Set F} (hE : MeasurableSet E) (hEfin : μF E ≠ ⊤)
    (hdisj : (s : Set ι).PairwiseDisjoint
      (fun i => (fun x => (((g i)⁻¹ : Fˣ) : F) * x) ⁻¹' E)) :
    μF.real (⋃ i ∈ s, (fun x => (((g i)⁻¹ : Fˣ) : F) * x) ⁻¹' E) = s.card * μF.real E := by
  have hv : ∀ i ∈ s, 𝒱 ((((g i)⁻¹ : Fˣ)) : F) = 1 := fun i hi => by
    rw [Units.val_inv_eq_inv_val, map_inv₀, hg i hi, inv_one]
  have heach : ∀ i ∈ s, μF ((fun x => (((g i)⁻¹ : Fˣ) : F) * x) ⁻¹' E) = μF E := fun i hi =>
    measure_preimage_mul_left_of_valuation_eq_one μF (hv i hi) hE
  rw [measureReal_biUnion_finset hdisj (fun i _ => (measurable_const_mul _) hE)
    (fun i hi => by rw [heach i hi]; exact hEfin)]
  rw [Finset.sum_congr rfl (fun i hi => by rw [measureReal_def, heach i hi, ← measureReal_def]),
    Finset.sum_const, nsmul_eq_mul]

include hϖ in
/-- The units of the valuation ring have measure `(1 - |ϖ|) μ(𝒪)`. -/
theorem measureReal_valuation_eq_one :
    μF.real {y : F | 𝒱 y = 1} = (1 - absF ϖ) * μF.real (uniformizerBall ϖ 0) := by
  have hset : {y : F | 𝒱 y = 1} = residueShell ϖ 1 0 := by
    ext y
    by_cases hy : y = 0
    · subst hy
      simp only [Set.mem_ofPred_eq, map_zero, zero_ne_one, false_iff]
      exact fun h => h.2 (zero_mem_uniformizerBall _)
    · have h1 := units_mem_residueShell_iff hϖ 1 0 (Units.mk0 y hy)
      have h2 := ord_eq_zero_iff hϖ (Units.mk0 y hy)
      rw [Units.val_mk0] at h1 h2
      simp only [Set.mem_ofPred_eq]
      rw [h1, ← h2]
      push_cast
      omega
  rw [hset, residueShell, measureReal_sdiff (uniformizerBall_anti hϖ (by omega))
      (measurableSet_uniformizerBall _) (isCompact_uniformizerBall _).measure_lt_top.ne,
    measureReal_uniformizerBall μF ((0 : ℤ) + ((1 : ℕ) : ℤ))]
  simp only [Nat.cast_one, zero_add, zpow_one]
  ring

theorem measurableSet_kpRootCongruenceSet (i : ℕ) :
    MeasurableSet (kpRootCongruenceSet ϖ n i) := by
  have h : kpRootCongruenceSet ϖ n i = (fun y : F => y ^ n - 1) ⁻¹' uniformizerBall ϖ (i : ℤ) := by
    ext y
    simp [kpRootCongruenceSet, uniformizerBall, zpow_natCast]
  rw [h]
  exact ((continuous_pow n).sub continuous_const).measurable (measurableSet_uniformizerBall _)

theorem measurableSet_kpCongruenceSet (ζ : F) (i : ℕ) :
    MeasurableSet (kpCongruenceSet ϖ ζ i) := by
  have h : kpCongruenceSet ϖ ζ i = (fun y : F => y - ζ) ⁻¹' uniformizerBall ϖ (i : ℤ) := by
    ext y
    simp [kpCongruenceSet, uniformizerBall, zpow_natCast]
  rw [h]
  exact measurable_sub_const ζ (measurableSet_uniformizerBall _)

theorem measurableSet_kpPowerUnitSet (hn : (n : F) ≠ 0) (i : ℕ) :
    MeasurableSet (kpPowerUnitSet ϖ n i) := by
  refine MeasurableSet.inter ?_ (isOpen_powerClassSet hn 1).measurableSet
  exact measurableSet_kpCongruenceSet (ϖ := ϖ) 1 i

include hϖ in
omit [MeasurableSpace F] [BorelSpace F] in
/-- `bⁿ` is an `n`-th power in `1 + ϖ^i 𝒪` exactly when `b` is in the root-level subgroup. -/
theorem pow_mem_kpPowerUnitSet_iff (hn0 : n ≠ 0) {i : ℕ} (hi : 1 ≤ i) (b : Fˣ) :
    ((b ^ n : Fˣ) : F) ∈ kpPowerUnitSet ϖ n i ↔ b ∈ kpRootLevelSubgroup n i := by
  rw [mem_kpRootLevelSubgroup_iff hϖ hn0 hi]
  simp only [kpPowerUnitSet, kpRootCongruenceSet, Set.mem_inter_iff, Set.mem_ofPred_eq,
    Units.val_pow_eq_pow_val]
  exact ⟨fun h => h.1, fun h => ⟨h, ⟨b, by rw [one_mul, Units.val_pow_eq_pow_val]⟩⟩⟩

include hϖ in
omit [MeasurableSpace F] [BorelSpace F] in
theorem exists_pow_eq_of_mem_kpPowerUnitSet (hn0 : n ≠ 0) {i : ℕ} (hi : 1 ≤ i) {p : F}
    (hp : p ∈ kpPowerUnitSet ϖ n i) :
    ∃ b ∈ kpRootLevelSubgroup n i, ((b ^ n : Fˣ) : F) = p := by
  obtain ⟨w, hw⟩ := hp.2
  rw [one_mul] at hw
  exact ⟨w, (pow_mem_kpPowerUnitSet_iff hϖ hn0 hi w).mp (hw ▸ hp), hw⟩

include hϖ in
/-- **Index argument.** For `i ≥ 1`, `μ(K_i) n = |n| μ(B_i)`, where `K_i` is the set of `n`-th
    powers in `1 + ϖ^i 𝒪` and `B_i` the set of their `n`-th roots: both are unions of the same
    number of disjoint unit translates, of `𝒪ˣ` and `𝒪^{×n}` respectively. -/
theorem measureReal_kpPowerUnitSet_mul (hn : (n : F) ≠ 0) (hμn : Nat.card (rootsOfUnity n F) = n)
    {i : ℕ} (hi : 1 ≤ i) :
    μF.real (kpPowerUnitSet ϖ n i) * n = absF (n : F) * μF.real (kpRootCongruenceSet ϖ n i) := by
  classical
  have hn0 : n ≠ 0 := fun h => hn (by rw [h, Nat.cast_zero])
  let A := FML.unitGroup F
  let Hs := (kpRootLevelSubgroup (F := F) n i).subgroupOf A
  have : Finite (A ⧸ Hs) := finite_quotient_kpRootLevelSubgroup hϖ hn0 hi
  let : Fintype (A ⧸ Hs) := Fintype.ofFinite _
  let g : A ⧸ Hs → Fˣ := fun q => ((q.out : A) : Fˣ)
  have hgA : ∀ q, 𝒱 (g q : F) = 1 := fun q => (Valuation.mem_unitGroup_iff _ _ _).mp (q.out).2
  have hmemB := mem_kpRootLevelSubgroup_iff hϖ hn0 hi
  have hclass : ∀ q q' : A ⧸ Hs, (g q)⁻¹ * g q' ∈ kpRootLevelSubgroup (F := F) n i → q = q' := by
    intro q q' h
    rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q']
    apply QuotientGroup.eq.mpr
    rw [Subgroup.mem_subgroupOf]
    simpa [g] using h
  have hrep : ∀ a : A, (g (QuotientGroup.mk a))⁻¹ * (a : Fˣ) ∈ kpRootLevelSubgroup (F := F) n i := by
    intro a
    have h := QuotientGroup.eq.mp (QuotientGroup.out_eq' (QuotientGroup.mk a : A ⧸ Hs))
    rw [Subgroup.mem_subgroupOf] at h
    simpa [g] using h
  -- (i) the units of `𝒪` are the disjoint translates of `B_i`
  have hS : {y : F | 𝒱 y = 1} = ⋃ q ∈ (Finset.univ : Finset (A ⧸ Hs)),
      (fun x => (((g q)⁻¹ : Fˣ) : F) * x) ⁻¹' kpRootCongruenceSet ϖ n i := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, Finset.mem_univ,
      exists_true_left]
    constructor
    · intro hy
      have hy0 : y ≠ 0 := fun h => by rw [h, map_zero] at hy; exact zero_ne_one hy
      let a : A := ⟨Units.mk0 y hy0, (Valuation.mem_unitGroup_iff _ _ _).mpr hy⟩
      refine ⟨QuotientGroup.mk a, ?_⟩
      have h := (hmemB _).mp (hrep a)
      simpa [a] using h
    · rintro ⟨q, hq⟩
      have h1 := valuation_eq_one_of_mem_kpRootCongruenceSet hϖ hn0 hi hq
      rw [map_mul, Units.val_inv_eq_inv_val, map_inv₀, hgA q, inv_one, one_mul] at h1
      exact h1
  have hSdisj : ((Finset.univ : Finset (A ⧸ Hs)) : Set (A ⧸ Hs)).PairwiseDisjoint
      (fun q => (fun x => (((g q)⁻¹ : Fˣ) : F) * x) ⁻¹' kpRootCongruenceSet ϖ n i) := by
    intro q _ q' _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro y hy hy'
    apply hne
    have hy1 : 𝒱 ((((g q)⁻¹ : Fˣ) : F) * y) = 1 :=
      valuation_eq_one_of_mem_kpRootCongruenceSet hϖ hn0 hi hy
    have hy0 : y ≠ 0 := by
      intro h
      rw [h, mul_zero, map_zero] at hy1
      exact zero_ne_one hy1
    have hb : (g q)⁻¹ * Units.mk0 y hy0 ∈ kpRootLevelSubgroup (F := F) n i :=
      (hmemB _).mpr (by simpa using hy)
    have hb' : (g q')⁻¹ * Units.mk0 y hy0 ∈ kpRootLevelSubgroup (F := F) n i :=
      (hmemB _).mpr (by simpa using hy')
    apply hclass
    have e : ((g q)⁻¹ * Units.mk0 y hy0) * ((g q')⁻¹ * Units.mk0 y hy0)⁻¹ = (g q)⁻¹ * g q' := by
      group
    rw [← e]
    exact Subgroup.mul_mem _ hb (Subgroup.inv_mem _ hb')
  -- (ii) the `n`-th powers of units are the disjoint translates of `K_i`
  have hK : unitPowerSet F n = ⋃ q ∈ (Finset.univ : Finset (A ⧸ Hs)),
      (fun x => ((((g q) ^ n)⁻¹ : Fˣ) : F) * x) ⁻¹' kpPowerUnitSet ϖ n i := by
    ext p
    simp only [Set.mem_iUnion, Set.mem_preimage, Finset.mem_univ, exists_true_left]
    rw [mem_unitPowerSet_iff hϖ hn0]
    constructor
    · rintro ⟨w, hw0, rfl⟩
      have hw1 : 𝒱 (w : F) = 1 := (ord_eq_zero_iff hϖ w).mp hw0
      let a : A := ⟨w, (Valuation.mem_unitGroup_iff _ _ _).mpr hw1⟩
      refine ⟨QuotientGroup.mk a, ?_⟩
      have hb := hrep a
      have e : ((((g (QuotientGroup.mk a)) ^ n)⁻¹ : Fˣ) : F) * ((w ^ n : Fˣ) : F) =
          ((((g (QuotientGroup.mk a))⁻¹ * (a : Fˣ)) ^ n : Fˣ) : F) := by
        rw [← Units.val_mul, mul_pow, inv_pow]
      rw [e]
      exact (pow_mem_kpPowerUnitSet_iff hϖ hn0 hi _).mpr hb
    · rintro ⟨q, hq⟩
      obtain ⟨b, hb, hbp⟩ := exists_pow_eq_of_mem_kpPowerUnitSet hϖ hn0 hi hq
      have hb1 : 𝒱 (b : F) = 1 :=
        valuation_eq_one_of_mem_kpRootCongruenceSet hϖ hn0 hi ((hmemB b).mp hb)
      refine ⟨g q * b, ?_, ?_⟩
      · rw [ord_eq_zero_iff, Units.val_mul, map_mul, hgA q, hb1, one_mul]
      · rw [mul_pow, Units.val_mul, hbp, ← mul_assoc, ← Units.val_mul, mul_inv_cancel,
          Units.val_one, one_mul]
  have hKdisj : ((Finset.univ : Finset (A ⧸ Hs)) : Set (A ⧸ Hs)).PairwiseDisjoint
      (fun q => (fun x => ((((g q) ^ n)⁻¹ : Fˣ) : F) * x) ⁻¹' kpPowerUnitSet ϖ n i) := by
    intro q _ q' _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro p hp hp'
    apply hne
    obtain ⟨b, hb, hbp⟩ := exists_pow_eq_of_mem_kpPowerUnitSet hϖ hn0 hi hp
    obtain ⟨b', hb', hbp'⟩ := exists_pow_eq_of_mem_kpPowerUnitSet hϖ hn0 hi hp'
    have hpq : p = ((g q ^ n * b ^ n : Fˣ) : F) := by
      rw [Units.val_mul, hbp, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
    have hpq' : p = ((g q' ^ n * b' ^ n : Fˣ) : F) := by
      rw [Units.val_mul, hbp', ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
    have heq : g q' ^ n * b' ^ n = g q ^ n * b ^ n := Units.ext (hpq'.symm.trans hpq)
    let ζ : Fˣ := (g q)⁻¹ * g q' * b' * b⁻¹
    have hζ : ζ ^ n = 1 := by
      simp only [ζ, mul_pow, inv_pow]
      rw [mul_assoc ((g q ^ n)⁻¹), heq, inv_mul_cancel_left, mul_inv_cancel]
    have hζB := mem_kpRootLevelSubgroup_of_pow_eq_one hϖ hn0 hi hζ
    apply hclass
    have e : ζ * (b * b'⁻¹) = (g q)⁻¹ * g q' := by
      simp only [ζ]
      group
    rw [← e]
    exact Subgroup.mul_mem _ hζB (Subgroup.mul_mem _ hb (Subgroup.inv_mem _ hb'))
  -- measures
  have hBfin : μF (kpRootCongruenceSet ϖ n i) ≠ ⊤ := by
    refine (lt_of_le_of_lt (measure_mono ?_) (isCompact_uniformizerBall (ϖ := ϖ) 0).measure_lt_top).ne
    intro y hy
    show 𝒱 y ≤ 𝒱 (ϖ : F) ^ (0 : ℤ)
    rw [zpow_zero, valuation_eq_one_of_mem_kpRootCongruenceSet hϖ hn0 hi hy]
  have hKfin : μF (kpPowerUnitSet ϖ n i) ≠ ⊤ := by
    refine (lt_of_le_of_lt (measure_mono ?_) (isCompact_uniformizerBall (ϖ := ϖ) 0).measure_lt_top).ne
    intro y hy
    show 𝒱 y ≤ 𝒱 (ϖ : F) ^ (0 : ℤ)
    rw [zpow_zero, valuation_eq_one_of_sub_one_le hϖ hi hy.1]
  have h1 := measureReal_biUnion_translates μF Finset.univ g (fun q _ => hgA q)
    (measurableSet_kpRootCongruenceSet (ϖ := ϖ) (n := n) i) hBfin hSdisj
  rw [← hS, measureReal_valuation_eq_one hϖ μF] at h1
  have h2 := measureReal_biUnion_translates μF Finset.univ (fun q => g q ^ n)
    (fun q _ => by rw [Units.val_pow_eq_pow_val, map_pow, hgA q, one_pow])
    (measurableSet_kpPowerUnitSet hn i) hKfin hKdisj
  rw [← hK, measureReal_unitPowerSet hϖ μF hn hμn, ← uniformizerBall_zero] at h2
  have hcard : (0 : ℝ) < (Finset.univ : Finset (A ⧸ Hs)).card := by
    exact_mod_cast Finset.card_pos.mpr Finset.univ_nonempty
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  apply mul_left_cancel₀ hcard.ne'
  rw [← mul_assoc, ← h2, mul_left_comm, ← h1]
  field_simp

end Index

section Character

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {ϖ : Fˣ} (hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ) {n : ℕ}
  (χ : Fˣ →* ℂˣ)

local notation "𝒱" => ValuativeRel.valuation F
local notation "absF" => LocalField.residueNormalizedAbsoluteValue F

open Classical in
/-- The inverse character `y ↦ χ(y)⁻¹` on `Fˣ`, extended by zero. -/
def kpInverseCharacterFunction (y : F) : ℂ :=
  if h : y = 0 then 0 else (((χ (Units.mk0 y h))⁻¹ : ℂˣ) : ℂ)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem kpInverseCharacterFunction_unit (a : Fˣ) :
    kpInverseCharacterFunction χ (a : F) = (((χ a)⁻¹ : ℂˣ) : ℂ) := by
  simp [kpInverseCharacterFunction, a.ne_zero]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem kpInverseCharacterFunction_mul {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    kpInverseCharacterFunction χ (x * y) =
      kpInverseCharacterFunction χ x * kpInverseCharacterFunction χ y := by
  have h1 := kpInverseCharacterFunction_unit χ (Units.mk0 x hx * Units.mk0 y hy)
  have h2 := kpInverseCharacterFunction_unit χ (Units.mk0 x hx)
  have h3 := kpInverseCharacterFunction_unit χ (Units.mk0 y hy)
  simp only [Units.val_mul, Units.val_mk0] at h1 h2 h3
  rw [h1, h2, h3, map_mul, mul_inv, Units.val_mul]

/-- The inverse character is continuous at every nonzero point. -/
theorem continuousAt_kpInverseCharacterFunction (hχ : Continuous χ) {y : F} (hy : y ≠ 0) :
    ContinuousAt (kpInverseCharacterFunction χ) y := by
  have he := IsOpenUnits.isOpenEmbedding_unitsVal (M := F)
  have hc : Continuous (kpInverseCharacterFunction χ ∘ (Units.val : Fˣ → F)) := by
    have : kpInverseCharacterFunction χ ∘ (Units.val : Fˣ → F) =
        fun a => (((χ a)⁻¹ : ℂˣ) : ℂ) := by
      funext a
      exact kpInverseCharacterFunction_unit χ a
    rw [this]
    exact Units.continuous_val.comp (continuous_inv.comp hχ)
  have := (he.continuousAt_iff (x := Units.mk0 y hy)).mp hc.continuousAt
  simpa using this

variable [MeasurableSpace F] [BorelSpace F] (μF : Measure F) [μF.IsAddHaarMeasure]

open Classical in
/-- **Orthogonality on a subgroup of units.** For a subgroup `G` of units of valuation one and
    the set `S ⊆ F` it fills, `∫_S χ⁻¹` is the measure of `S` if `χ` is trivial on `G`, and `0`
    otherwise. -/
theorem integral_indicator_kpInverseCharacterFunction (G : Subgroup Fˣ) (S : Set F)
    (hSm : MeasurableSet S) (hS : ∀ y : F, y ∈ S ↔ ∃ h : y ≠ 0, Units.mk0 y h ∈ G)
    (hG1 : ∀ g ∈ G, 𝒱 (g : F) = 1) :
    ∫ y, S.indicator (kpInverseCharacterFunction χ) y ∂μF =
      if ∀ g ∈ G, χ g = 1 then (μF.real S : ℂ) else 0 := by
  have hne : ∀ x ∈ S, x ≠ 0 := fun x hx => ((hS x).mp hx).1
  have hmk : ∀ x (hx : x ∈ S), Units.mk0 x (hne x hx) ∈ G := fun x hx => by
    obtain ⟨h, hG⟩ := (hS x).mp hx
    exact hG
  rw [integral_indicator hSm]
  rw [setIntegral_multiplicative μF S hSm
    (fun x hx => by simpa using hG1 _ (hmk x hx))
    (fun x hx y hy => (hS _).mpr ⟨mul_ne_zero (hne x hx) (hne y hy), by
      have := Subgroup.mul_mem _ (hmk x hx) (hmk y hy)
      convert this using 1
      ext
      simp⟩)
    (fun x hx => (hS _).mpr ⟨inv_ne_zero (hne x hx), by
      have := Subgroup.inv_mem _ (hmk x hx)
      convert this using 1
      ext
      simp⟩)
    (kpInverseCharacterFunction χ)
    (fun x hx y hy => kpInverseCharacterFunction_mul χ (hne x hx) (hne y hy))]
  have hiff : (∀ x ∈ S, kpInverseCharacterFunction χ x = 1) ↔ ∀ g ∈ G, χ g = 1 := by
    constructor
    · intro h g hg
      have hgS : (g : F) ∈ S := (hS _).mpr ⟨g.ne_zero, by simpa using hg⟩
      have h1 := h _ hgS
      rw [kpInverseCharacterFunction_unit] at h1
      have h2 : (χ g)⁻¹ = 1 := Units.ext h1
      exact inv_eq_one.mp h2
    · intro h x hx
      rw [show x = ((Units.mk0 x (hne x hx) : Fˣ) : F) from rfl, kpInverseCharacterFunction_unit,
        h _ (hmk x hx), inv_one, Units.val_one]
  simp only [hiff]

include hϖ in
open Classical in
/-- Orthogonality on the root-level sets `B_i`, `i ≥ 1`. -/
theorem integral_indicator_kpRootCongruenceSet (hn0 : n ≠ 0) {i : ℕ} (hi : 1 ≤ i) :
    ∫ y, (kpRootCongruenceSet ϖ n i).indicator (kpInverseCharacterFunction χ) y ∂μF =
      if ∀ g ∈ kpRootLevelSubgroup n i, χ g = 1 then
        (μF.real (kpRootCongruenceSet ϖ n i) : ℂ) else 0 := by
  apply integral_indicator_kpInverseCharacterFunction χ μF _ _
    (measurableSet_kpRootCongruenceSet i)
  · intro y
    constructor
    · intro hy
      have h1 := valuation_eq_one_of_mem_kpRootCongruenceSet hϖ hn0 hi hy
      have hy0 : y ≠ 0 := fun h => by rw [h, map_zero] at h1; exact zero_ne_one h1
      exact ⟨hy0, (mem_kpRootLevelSubgroup_iff hϖ hn0 hi _).mpr (by simpa using hy)⟩
    · rintro ⟨hy0, hG⟩
      simpa using (mem_kpRootLevelSubgroup_iff hϖ hn0 hi _).mp hG
  · intro g hg
    exact valuation_eq_one_of_mem_kpRootCongruenceSet hϖ hn0 hi
      ((mem_kpRootLevelSubgroup_iff hϖ hn0 hi g).mp hg)

include hϖ in
open Classical in
/-- Orthogonality on the principal units `1 + ϖ^j 𝒪`, `j ≥ 1`. -/
theorem integral_indicator_kpCongruenceSet_one {j : ℕ} (hj : 1 ≤ j) :
    ∫ y, (kpCongruenceSet ϖ 1 j).indicator (kpInverseCharacterFunction χ) y ∂μF =
      if ∀ g ∈ (LocalFieldData.ofInstances F).principalUnits j, χ g = 1 then
        (μF.real (kpCongruenceSet ϖ 1 j) : ℂ) else 0 := by
  apply integral_indicator_kpInverseCharacterFunction χ μF _ _ (measurableSet_kpCongruenceSet 1 j)
  · intro y
    constructor
    · intro hy
      have h1 := valuation_eq_one_of_sub_one_le hϖ hj hy
      have hy0 : y ≠ 0 := fun h => by rw [h, map_zero] at h1; exact zero_ne_one h1
      exact ⟨hy0, (mem_principalUnits_ofInstances_iff hϖ j _).mpr ⟨by simpa using h1,
        by simpa [kpCongruenceSet] using hy⟩⟩
    · rintro ⟨hy0, hG⟩
      simpa [kpCongruenceSet] using ((mem_principalUnits_ofInstances_iff hϖ j _).mp hG).2
  · intro g hg
    exact ((mem_principalUnits_ofInstances_iff hϖ j g).mp hg).1

end Character

section Counting

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {ϖ : Fˣ} (hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ) {n : ℕ}

local notation "𝒱" => ValuativeRel.valuation F

open Classical in
variable (ϖ) in
/-- The order of an element of `F` (`0` at `0`). -/
def kpOrder (x : F) : ℤ := if h : x = 0 then 0 else ord hϖ (Units.mk0 x h)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem kpOrder_unit (a : Fˣ) : kpOrder ϖ hϖ (a : F) = ord hϖ a := by
  simp [kpOrder, a.ne_zero]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem kpOrder_mul {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    kpOrder ϖ hϖ (x * y) = kpOrder ϖ hϖ x + kpOrder ϖ hϖ y := by
  have h1 := kpOrder_unit hϖ (Units.mk0 x hx * Units.mk0 y hy)
  have h2 := kpOrder_unit hϖ (Units.mk0 x hx)
  have h3 := kpOrder_unit hϖ (Units.mk0 y hy)
  simp only [Units.val_mul, Units.val_mk0] at h1 h2 h3
  rw [h1, h2, h3, ord_mul]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem kpOrder_prod {ι : Type*} (s : Finset ι) (f : ι → F) (hf : ∀ i ∈ s, f i ≠ 0) :
    kpOrder ϖ hϖ (∏ i ∈ s, f i) = ∑ i ∈ s, kpOrder ϖ hϖ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, show (1 : F) = ((1 : Fˣ) : F) from rfl,
      kpOrder_unit, ord_eq_zero_iff, Units.val_one, map_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      kpOrder_mul hϖ (hf a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.mpr fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem valuation_le_pow_iff_kpOrder {x : F} (hx : x ≠ 0) (k : ℕ) :
    𝒱 x ≤ 𝒱 (ϖ : F) ^ k ↔ (k : ℤ) ≤ kpOrder ϖ hϖ x := by
  have h := valuation_le_zpow_iff hϖ (Units.mk0 x hx) k
  rw [zpow_natCast, Units.val_mk0] at h
  have h2 := kpOrder_unit hϖ (Units.mk0 x hx)
  rw [Units.val_mk0] at h2
  rw [h, h2]

/-- Counting the levels `j + 1 ≤ a` below a bound `L ≥ a`. -/
theorem sum_range_ite_le {α : Type*} [AddCommMonoid α] (L : ℕ) (a : ℤ) (ha : a ≤ L) (c : α) :
    ∑ j ∈ Finset.range L, (if (j : ℤ) + 1 ≤ a then c else 0) = a.toNat • c := by
  classical
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
  congr 1
  have : (Finset.range L).filter (fun j : ℕ => (j : ℤ) + 1 ≤ a) = Finset.range a.toNat := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [this, Finset.card_range]

theorem tsum_ite_le {α : Type*} [AddCommMonoid α] [TopologicalSpace α] (a : ℤ) (c : α) :
    ∑' j : ℕ, (if (j : ℤ) + 1 ≤ a then c else 0) = a.toNat • c := by
  rw [tsum_eq_sum (s := Finset.range a.toNat)]
  · exact sum_range_ite_le _ a (Int.self_le_toNat a) c
  · intro j hj
    have := Finset.mem_range.not.mp hj
    exact ite_eq_right (fun h => by omega)

theorem tsum_sum_ite_le {α : Type*} [AddCommMonoid α] [TopologicalSpace α] {ι : Type*}
    (s : Finset ι) (a : ι → ℤ) (ha : ∀ i ∈ s, 0 ≤ a i) (c : α) :
    ∑' j : ℕ, ∑ i ∈ s, (if (j : ℤ) + 1 ≤ a i then c else 0) = (∑ i ∈ s, a i).toNat • c := by
  have hle : ∀ i ∈ s, a i ≤ ∑ i ∈ s, a i := fun i hi => Finset.single_le_sum ha hi
  have hS : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg ha
  rw [tsum_eq_sum (s := Finset.range (∑ i ∈ s, a i).toNat)]
  · rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl fun i hi => sum_range_ite_le _ (a i)
      ((hle i hi).trans (Int.self_le_toNat _)) c]
    rw [← Finset.sum_smul]
    congr 1
    have h1 : ((∑ i ∈ s, (a i).toNat : ℕ) : ℤ) = ∑ i ∈ s, a i := by
      push_cast
      exact Finset.sum_congr rfl fun i hi => Int.toNat_of_nonneg (ha i hi)
    omega
  · intro j hj
    have := Finset.mem_range.not.mp hj
    refine Finset.sum_eq_zero fun i hi => ite_eq_right (fun h => ?_)
    have := hle i hi
    omega

include hϖ in
omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- **The local identity, pointwise.** Off the `n`-th roots of unity, the number of levels `i ≥ 1`
    with `yⁿ ∈ 1 + ϖ^i 𝒪` is the total number of levels `j ≥ 1` with `y ∈ ζ + ϖ^j 𝒪`, over the
    `n`-th roots of unity `ζ`: `yⁿ - 1 = ∏_ζ (y - ζ)`. -/
theorem tsum_indicator_kpRootCongruenceSet_eq {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    {ζ₀ : F} (hζ₀ : IsPrimitiveRoot ζ₀ n) (hn0 : n ≠ 0) (φ : F → α) {y : F} (hy : y ^ n ≠ 1) :
    ∑' i : ℕ, (kpRootCongruenceSet ϖ n (i + 1)).indicator φ y =
      ∑' j : ℕ, ∑ ζ ∈ Polynomial.nthRootsFinset n (1 : F),
        (kpCongruenceSet ϖ ζ (j + 1)).indicator φ y := by
  classical
  have hpos : 0 < n := Nat.pos_of_ne_zero hn0
  have hζmem : ∀ ζ ∈ Polynomial.nthRootsFinset n (1 : F), ζ ^ n = 1 := fun ζ hζ =>
    (Polynomial.mem_nthRootsFinset hpos 1).mp hζ
  have hζ1 : ∀ ζ ∈ Polynomial.nthRootsFinset n (1 : F), 𝒱 ζ = 1 := fun ζ hζ => by
    have h := congrArg 𝒱 (hζmem ζ hζ)
    rw [map_pow, map_one] at h
    exact (pow_eq_one_iff.mp h).resolve_right hn0
  by_cases hy1 : 𝒱 y = 1
  · have hy0 : y ≠ 0 := fun h => by rw [h, map_zero] at hy1; exact zero_ne_one hy1
    have hsub : ∀ ζ ∈ Polynomial.nthRootsFinset n (1 : F), y - ζ ≠ 0 := fun ζ hζ h => by
      apply hy
      rw [sub_eq_zero.mp h, hζmem ζ hζ]
    have hprod : y ^ n - 1 = ∏ ζ ∈ Polynomial.nthRootsFinset n (1 : F), (y - ζ) := by
      have h := congrArg (Polynomial.eval y) (Polynomial.X_pow_sub_one_eq_prod hpos hζ₀)
      simpa [Polynomial.eval_prod] using h
    have hL : ∀ i : ℕ, (kpRootCongruenceSet ϖ n (i + 1)).indicator φ y =
        if (i : ℤ) + 1 ≤ kpOrder ϖ hϖ (y ^ n - 1) then φ y else 0 := by
      intro i
      rw [Set.indicator_apply]
      congr 1
      simp only [kpRootCongruenceSet, Set.mem_ofPred_eq, eq_iff_iff]
      rw [valuation_le_pow_iff_kpOrder hϖ (sub_ne_zero.mpr hy)]
      push_cast
      rfl
    have hR : ∀ j : ℕ, ∀ ζ ∈ Polynomial.nthRootsFinset n (1 : F),
        (kpCongruenceSet ϖ ζ (j + 1)).indicator φ y =
          if (j : ℤ) + 1 ≤ kpOrder ϖ hϖ (y - ζ) then φ y else 0 := by
      intro j ζ hζ
      rw [Set.indicator_apply]
      congr 1
      simp only [kpCongruenceSet, Set.mem_ofPred_eq, eq_iff_iff]
      rw [valuation_le_pow_iff_kpOrder hϖ (hsub ζ hζ)]
      push_cast
      rfl
    have hnonneg : ∀ ζ ∈ Polynomial.nthRootsFinset n (1 : F), 0 ≤ kpOrder ϖ hϖ (y - ζ) := by
      intro ζ hζ
      have h : 𝒱 (y - ζ) ≤ 𝒱 (ϖ : F) ^ (0 : ℕ) := by
        rw [pow_zero]
        exact (Valuation.map_sub _ _ _).trans (max_le hy1.le (hζ1 ζ hζ).le)
      have := (valuation_le_pow_iff_kpOrder hϖ (hsub ζ hζ) 0).mp h
      simpa using this
    have hR' : ∀ j : ℕ, ∑ ζ ∈ Polynomial.nthRootsFinset n (1 : F),
        (kpCongruenceSet ϖ ζ (j + 1)).indicator φ y = ∑ ζ ∈ Polynomial.nthRootsFinset n (1 : F),
          if (j : ℤ) + 1 ≤ kpOrder ϖ hϖ (y - ζ) then φ y else 0 := fun j =>
      Finset.sum_congr rfl (hR j)
    simp only [hL, hR']
    rw [tsum_ite_le, tsum_sum_ite_le _ _ hnonneg, hprod, kpOrder_prod hϖ _ _ hsub]
  · have h1 : ∀ i : ℕ, (kpRootCongruenceSet ϖ n (i + 1)).indicator φ y = 0 := fun i =>
      Set.indicator_of_notMem (fun h => hy1
        (valuation_eq_one_of_mem_kpRootCongruenceSet hϖ hn0 (by omega) h)) _
    have h2 : ∀ j : ℕ, ∑ ζ ∈ Polynomial.nthRootsFinset n (1 : F),
        (kpCongruenceSet ϖ ζ (j + 1)).indicator φ y = 0 := fun j =>
      Finset.sum_eq_zero fun ζ hζ => Set.indicator_of_notMem (fun h => hy1
        (valuation_eq_one_of_mem_kpCongruenceSet hϖ (by omega) (hζ1 ζ hζ) h)) _
    simp only [h1, h2, tsum_zero]

end Counting

section NormBound

/-- `∫ ‖1_S ψ‖ ≤ C μ(S)` for a bound `C` of `ψ` on `S`. -/
theorem integral_norm_indicator_le {X : Type*} [MeasurableSpace X] (ν : Measure X) {ψ : X → ℂ}
    {S : Set X} (hSm : MeasurableSet S)
    (hSfin : ν S ≠ ⊤) (hint : Integrable (S.indicator ψ) ν) {C : ℝ}
    (hC : ∀ y ∈ S, ‖ψ y‖ ≤ C) :
    ∫ y, ‖S.indicator ψ y‖ ∂ν ≤ ν.real S * C := by
  have hg : Integrable (S.indicator (fun _ => C)) ν :=
    (integrable_indicator_iff hSm).mpr (integrableOn_const hSfin)
  calc ∫ y, ‖S.indicator ψ y‖ ∂ν ≤ ∫ y, S.indicator (fun _ => C) y ∂ν := by
        refine integral_mono hint.norm hg fun y => ?_
        by_cases hy : y ∈ S
        · simp only [Set.indicator_of_mem hy]
          exact hC y hy
        · simp [Set.indicator_of_notMem hy]
    _ = ν.real S * C := by rw [integral_indicator_const C hSm, smul_eq_mul]

end NormBound

section LocalIdentity

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {ϖ : Fˣ} (hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ) {n : ℕ}
  (χ : Fˣ →* ℂˣ)
  [MeasurableSpace F] [BorelSpace F] (μF : Measure F) [μF.IsAddHaarMeasure]

local notation "𝒱" => ValuativeRel.valuation F
local notation "absF" => LocalField.residueNormalizedAbsoluteValue F

omit [MeasurableSpace F] [BorelSpace F] in
theorem isOpen_uniformizerBall (k : ℤ) : IsOpen (uniformizerBall ϖ k) := by
  have h : uniformizerBall ϖ k = {x : F | 𝒱 x ≤ 𝒱 (((ϖ ^ k : Fˣ)) : F)} := by
    ext x
    simp [uniformizerBall, Units.val_zpow_eq_zpow_val, map_zpow₀]
  rw [h]
  exact HarmonicAnalysis.isOpen_setOf_valuation_le _

include hϖ in
omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] in
theorem setOf_valuation_eq_one_eq_residueShell : {y : F | 𝒱 y = 1} = residueShell ϖ 1 0 := by
  ext y
  by_cases hy : y = 0
  · subst hy
    simp only [Set.mem_ofPred_eq, map_zero, zero_ne_one, false_iff]
    exact fun h => h.2 (zero_mem_uniformizerBall _)
  · have h1 := units_mem_residueShell_iff hϖ 1 0 (Units.mk0 y hy)
    have h2 := ord_eq_zero_iff hϖ (Units.mk0 y hy)
    rw [Units.val_mk0] at h1 h2
    simp only [Set.mem_ofPred_eq]
    rw [h1, ← h2]
    push_cast
    omega

include hϖ in
omit [MeasurableSpace F] [BorelSpace F] in
theorem isCompact_setOf_valuation_eq_one : IsCompact {y : F | 𝒱 y = 1} := by
  rw [setOf_valuation_eq_one_eq_residueShell hϖ, residueShell]
  exact (isCompact_uniformizerBall 0).diff (isOpen_uniformizerBall _)

include hϖ in
omit [MeasurableSpace F] [BorelSpace F] in
/-- The inverse character is bounded on the units of the valuation ring. -/
theorem exists_bound_kpInverseCharacterFunction (hχ : Continuous χ) :
    ∃ C, ∀ y : F, 𝒱 y = 1 → ‖kpInverseCharacterFunction χ y‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_setOf_valuation_eq_one hϖ).exists_bound_of_continuousOn
    (f := kpInverseCharacterFunction χ) fun y hy =>
      (continuousAt_kpInverseCharacterFunction χ hχ (fun h => by
        have : 𝒱 y = 1 := hy
        rw [h, map_zero] at this
        exact zero_ne_one this)).continuousWithinAt
  exact ⟨C, fun y hy => hC y hy⟩

include hϖ in
/-- The inverse character is integrable on every measurable set of units. -/
theorem integrable_indicator_kpInverseCharacterFunction (hχ : Continuous χ) {S : Set F}
    (hSm : MeasurableSet S) (hS : ∀ y ∈ S, 𝒱 y = 1) :
    Integrable (S.indicator (kpInverseCharacterFunction χ)) μF := by
  have hK := isCompact_setOf_valuation_eq_one hϖ
  have hon : IntegrableOn (kpInverseCharacterFunction χ) {y : F | 𝒱 y = 1} μF :=
    ContinuousOn.integrableOn_compact hK fun y hy =>
      (continuousAt_kpInverseCharacterFunction χ hχ (fun h => by
        have : 𝒱 y = 1 := hy
        rw [h, map_zero] at this
        exact zero_ne_one this)).continuousWithinAt
  exact (integrable_indicator_iff hSm).mpr (hon.mono_set hS)

/-- The congruence sets are translates of balls. -/
theorem measureReal_kpCongruenceSet (ζ : F) (j : ℕ) :
    μF.real (kpCongruenceSet ϖ ζ j) = absF ϖ ^ (j : ℤ) * μF.real (uniformizerBall ϖ 0) := by
  have h : kpCongruenceSet ϖ ζ j = (fun y : F => y + (-ζ)) ⁻¹' uniformizerBall ϖ (j : ℤ) := by
    ext y
    simp [kpCongruenceSet, uniformizerBall, zpow_natCast, sub_eq_add_neg]
  rw [h, measureReal_def, measure_preimage_add_right, ← measureReal_def,
    measureReal_uniformizerBall μF]

theorem measure_kpCongruenceSet_ne_top (ζ : F) (j : ℕ) :
    μF (kpCongruenceSet ϖ ζ j) ≠ ⊤ := by
  have h : kpCongruenceSet ϖ ζ j = (fun y : F => y + (-ζ)) ⁻¹' uniformizerBall ϖ (j : ℤ) := by
    ext y
    simp [kpCongruenceSet, uniformizerBall, zpow_natCast, sub_eq_add_neg]
  rw [h, measure_preimage_add_right]
  exact (isCompact_uniformizerBall _).measure_lt_top.ne

/-- Translating by an `n`-th root of unity `ζ`, on which `χ` is trivial. -/
theorem integral_indicator_kpCongruenceSet_root {ζ : F} (hζ0 : ζ ≠ 0)
    (hζ1 : 𝒱 ζ = 1) (hχζ : χ (Units.mk0 ζ hζ0) = 1) (j : ℕ) :
    ∫ y, (kpCongruenceSet ϖ ζ j).indicator (kpInverseCharacterFunction χ) y ∂μF =
      ∫ y, (kpCongruenceSet ϖ 1 j).indicator (kpInverseCharacterFunction χ) y ∂μF := by
  have habs : absF ζ = 1 := LocalField.residueNormalizedAbsoluteValue_unit F (Units.mk0 ζ hζ0)
    ((Valuation.mem_unitGroup_iff _ _ _).mpr hζ1)
  have h := integral_comp_mul_left_residueAbs μF ζ hζ0
    ((kpCongruenceSet ϖ ζ j).indicator (kpInverseCharacterFunction χ))
  rw [habs, Complex.ofReal_one, inv_one, one_mul] at h
  rw [← h]
  congr 1
  funext t
  have hmem : ζ * t ∈ kpCongruenceSet ϖ ζ j ↔ t ∈ kpCongruenceSet ϖ 1 j := by
    simp only [kpCongruenceSet, Set.mem_ofPred_eq]
    rw [show ζ * t - ζ = ζ * (t - 1) by ring, map_mul, hζ1, one_mul]
  by_cases ht : t ∈ kpCongruenceSet ϖ 1 j
  · rw [Set.indicator_of_mem (hmem.mpr ht), Set.indicator_of_mem ht]
    by_cases ht0 : t = 0
    · subst ht0
      simp [kpInverseCharacterFunction]
    · rw [kpInverseCharacterFunction_mul χ hζ0 ht0, show ζ = ((Units.mk0 ζ hζ0 : Fˣ) : F) from rfl,
        kpInverseCharacterFunction_unit, hχζ, inv_one, Units.val_one, one_mul]
  · rw [Set.indicator_of_notMem (fun h' => ht (hmem.mp h')), Set.indicator_of_notMem ht]

include hϖ in
/-- The root-level sets have summable measures: `μ(B_i) ≤ (n / |n|) |ϖ|^i μ(𝒪)`. -/
theorem measureReal_kpRootCongruenceSet_le {ζ₀ : F} (hζ₀ : IsPrimitiveRoot ζ₀ n)
    (hn : (n : F) ≠ 0) {i : ℕ} (hi : 1 ≤ i) :
    μF.real (kpRootCongruenceSet ϖ n i) ≤
      n / absF (n : F) * (absF ϖ ^ i * μF.real (uniformizerBall ϖ 0)) := by
  have hn0 : n ≠ 0 := fun h => hn (by rw [h, Nat.cast_zero])
  have : NeZero n := ⟨hn0⟩
  have hidx := measureReal_kpPowerUnitSet_mul hϖ μF hn hζ₀.card_rootsOfUnity hi
  have hKU : μF.real (kpPowerUnitSet ϖ n i) ≤ μF.real (kpCongruenceSet ϖ 1 i) :=
    measureReal_mono (fun p hp => hp.1) (measure_kpCongruenceSet_ne_top μF 1 i)
  rw [measureReal_kpCongruenceSet, zpow_natCast] at hKU
  have hapos : 0 < absF (n : F) := (LocalField.residueNormalizedAbsoluteValue F).pos hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  rw [div_mul_eq_mul_div, le_div_iff₀ hapos, mul_comm _ (absF (n : F)), ← hidx,
    mul_comm (n : ℝ)]
  exact mul_le_mul_of_nonneg_right hKU hnpos.le

include hϖ in
/-- **The local identity.** For `χ` continuous and trivial on the `n`-th roots of unity,
    `∑_{i ≥ 1} ∫_{B_i} χ⁻¹ = n ∑_{j ≥ 1} ∫_{1 + ϖ^j 𝒪} χ⁻¹`, where `B_i` is the set of `y` with
    `yⁿ ∈ 1 + ϖ^i 𝒪`. -/
theorem tsum_integral_kpRootCongruenceSet {ζ₀ : F} (hζ₀ : IsPrimitiveRoot ζ₀ n)
    (hn : (n : F) ≠ 0) (hχ : Continuous χ) (hη : ∀ ζ : Fˣ, ζ ^ n = 1 → χ ζ = 1) :
    ∑' i : ℕ, ∫ y, (kpRootCongruenceSet ϖ n (i + 1)).indicator
        (kpInverseCharacterFunction χ) y ∂μF =
      n * ∑' j : ℕ, ∫ y, (kpCongruenceSet ϖ 1 (j + 1)).indicator
        (kpInverseCharacterFunction χ) y ∂μF := by
  classical
  have hn0 : n ≠ 0 := fun h => hn (by rw [h, Nat.cast_zero])
  have hpos : 0 < n := Nat.pos_of_ne_zero hn0
  obtain ⟨C, hC⟩ := exists_bound_kpInverseCharacterFunction hϖ χ hχ
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 1 (map_one _))
  have hr0 : 0 ≤ absF ϖ := (residueAbs_uniformizer_pos (ϖ := ϖ)).le
  have hr1 : absF ϖ < 1 := residueAbs_uniformizer_lt_one hϖ
  have hm0 : 0 ≤ μF.real (uniformizerBall ϖ 0) := measureReal_nonneg
  have hZcard : (Polynomial.nthRootsFinset n (1 : F)).card = n :=
    IsPrimitiveRoot.card_nthRootsFinset hζ₀
  have hζmem : ∀ ζ ∈ Polynomial.nthRootsFinset n (1 : F), ζ ^ n = 1 := fun ζ hζ =>
    (Polynomial.mem_nthRootsFinset hpos 1).mp hζ
  have hζ1 : ∀ ζ ∈ Polynomial.nthRootsFinset n (1 : F), 𝒱 ζ = 1 := fun ζ hζ => by
    have h := congrArg 𝒱 (hζmem ζ hζ)
    rw [map_pow, map_one] at h
    exact (pow_eq_one_iff.mp h).resolve_right hn0
  have hζ0 : ∀ ζ ∈ Polynomial.nthRootsFinset n (1 : F), ζ ≠ 0 := fun ζ hζ h => by
    have := hζ1 ζ hζ
    rw [h, map_zero] at this
    exact zero_ne_one this
  -- the root-level side
  have hB1 : ∀ i : ℕ, ∀ y ∈ kpRootCongruenceSet ϖ n (i + 1), 𝒱 y = 1 := fun i y hy =>
    valuation_eq_one_of_mem_kpRootCongruenceSet hϖ hn0 (by omega) hy
  have hBint : ∀ i : ℕ, Integrable ((kpRootCongruenceSet ϖ n (i + 1)).indicator
      (kpInverseCharacterFunction χ)) μF := fun i =>
    integrable_indicator_kpInverseCharacterFunction hϖ χ μF hχ
      (measurableSet_kpRootCongruenceSet (i + 1)) (hB1 i)
  have hBfin : ∀ i : ℕ, μF (kpRootCongruenceSet ϖ n (i + 1)) ≠ ⊤ := fun i =>
    (lt_of_le_of_lt (measure_mono fun y hy => show 𝒱 y ≤ 𝒱 (ϖ : F) ^ (0 : ℤ) by
      rw [zpow_zero, hB1 i y hy]) (isCompact_uniformizerBall (ϖ := ϖ) 0).measure_lt_top).ne
  have hsum1 : Summable fun i : ℕ => ∫ y, ‖(kpRootCongruenceSet ϖ n (i + 1)).indicator
      (kpInverseCharacterFunction χ) y‖ ∂μF := by
    refine Summable.of_nonneg_of_le (fun i => integral_nonneg fun y => norm_nonneg _)
      (fun i => (integral_norm_indicator_le μF (measurableSet_kpRootCongruenceSet (i + 1))
        (hBfin i) (hBint i) fun y hy => hC y (hB1 i y hy)).trans
        (mul_le_mul_of_nonneg_right (measureReal_kpRootCongruenceSet_le hϖ μF hζ₀ hn
          (by omega)) hC0)) ?_
    have hg : Summable fun i : ℕ => absF ϖ ^ (i + 1) :=
      (summable_geometric_of_lt_one hr0 hr1).mul_left (absF ϖ) |>.congr fun i => by ring
    exact ((hg.mul_right (μF.real (uniformizerBall ϖ 0))).mul_left
      (n / absF (n : F))).mul_right C
  -- the root-of-unity side
  have hU1 : ∀ j : ℕ, ∀ ζ ∈ Polynomial.nthRootsFinset n (1 : F),
      ∀ y ∈ kpCongruenceSet ϖ ζ (j + 1), 𝒱 y = 1 := fun j ζ hζ y hy =>
    valuation_eq_one_of_mem_kpCongruenceSet hϖ (by omega) (hζ1 ζ hζ) hy
  have hUint : ∀ j : ℕ, ∀ ζ ∈ Polynomial.nthRootsFinset n (1 : F),
      Integrable ((kpCongruenceSet ϖ ζ (j + 1)).indicator (kpInverseCharacterFunction χ)) μF :=
    fun j ζ hζ => integrable_indicator_kpInverseCharacterFunction hϖ χ μF hχ
      (measurableSet_kpCongruenceSet ζ (j + 1)) (hU1 j ζ hζ)
  have hUsumint : ∀ j : ℕ, Integrable (fun y => ∑ ζ ∈ Polynomial.nthRootsFinset n (1 : F),
      (kpCongruenceSet ϖ ζ (j + 1)).indicator (kpInverseCharacterFunction χ) y) μF := fun j =>
    integrable_finsetSum _ fun ζ hζ => hUint j ζ hζ
  have hsum3 : Summable fun j : ℕ => ∫ y, ‖∑ ζ ∈ Polynomial.nthRootsFinset n (1 : F),
      (kpCongruenceSet ϖ ζ (j + 1)).indicator (kpInverseCharacterFunction χ) y‖ ∂μF := by
    have hbound : ∀ j : ℕ, ∫ y, ‖∑ ζ ∈ Polynomial.nthRootsFinset n (1 : F),
        (kpCongruenceSet ϖ ζ (j + 1)).indicator (kpInverseCharacterFunction χ) y‖ ∂μF ≤
          n * (absF ϖ ^ (j + 1) * μF.real (uniformizerBall ϖ 0) * C) := by
      intro j
      calc ∫ y, ‖∑ ζ ∈ Polynomial.nthRootsFinset n (1 : F),
            (kpCongruenceSet ϖ ζ (j + 1)).indicator (kpInverseCharacterFunction χ) y‖ ∂μF
          ≤ ∫ y, ∑ ζ ∈ Polynomial.nthRootsFinset n (1 : F),
            ‖(kpCongruenceSet ϖ ζ (j + 1)).indicator (kpInverseCharacterFunction χ) y‖ ∂μF :=
            integral_mono (hUsumint j).norm
              (integrable_finsetSum _ fun ζ hζ => (hUint j ζ hζ).norm)
              fun y => norm_sum_le _ _
        _ = ∑ ζ ∈ Polynomial.nthRootsFinset n (1 : F), ∫ y,
            ‖(kpCongruenceSet ϖ ζ (j + 1)).indicator (kpInverseCharacterFunction χ) y‖ ∂μF :=
            integral_finsetSum _ fun ζ hζ => (hUint j ζ hζ).norm
        _ ≤ ∑ ζ ∈ Polynomial.nthRootsFinset n (1 : F),
            absF ϖ ^ (j + 1) * μF.real (uniformizerBall ϖ 0) * C := by
            refine Finset.sum_le_sum fun ζ hζ => ?_
            have h := integral_norm_indicator_le μF (measurableSet_kpCongruenceSet ζ (j + 1))
              (measure_kpCongruenceSet_ne_top μF ζ (j + 1)) (hUint j ζ hζ)
              fun y hy => hC y (hU1 j ζ hζ y hy)
            rwa [measureReal_kpCongruenceSet, zpow_natCast] at h
        _ = n * (absF ϖ ^ (j + 1) * μF.real (uniformizerBall ϖ 0) * C) := by
            rw [Finset.sum_const, hZcard, nsmul_eq_mul]
    refine Summable.of_nonneg_of_le (fun j => integral_nonneg fun y => norm_nonneg _) hbound ?_
    have hg : Summable fun j : ℕ => absF ϖ ^ (j + 1) :=
      (summable_geometric_of_lt_one hr0 hr1).mul_left (absF ϖ) |>.congr fun i => by ring
    exact ((hg.mul_right (μF.real (uniformizerBall ϖ 0))).mul_right C).mul_left (n : ℝ)
  -- the pointwise identity off the null set of roots of unity
  have hnull : μF {y : F | y ^ n = 1} = 0 := by
    have : NullSingletonClass μF := ⟨measure_singleton_eq_zero hϖ μF⟩
    exact measure_mono_null (fun y hy => Finset.mem_coe.mpr
      ((Polynomial.mem_nthRootsFinset hpos 1).mpr hy))
      ((Polynomial.nthRootsFinset n (1 : F)).finite_toSet.measure_zero μF)
  have hae : ∀ᵐ y ∂μF, y ^ n ≠ 1 := by
    rw [ae_iff]
    simpa only [ne_eq, not_not] using hnull
  have hstep4 : ∀ j : ℕ, ∫ y, ∑ ζ ∈ Polynomial.nthRootsFinset n (1 : F),
      (kpCongruenceSet ϖ ζ (j + 1)).indicator (kpInverseCharacterFunction χ) y ∂μF =
        n * ∫ y, (kpCongruenceSet ϖ 1 (j + 1)).indicator (kpInverseCharacterFunction χ) y ∂μF := by
    intro j
    rw [integral_finsetSum _ fun ζ hζ => hUint j ζ hζ]
    rw [Finset.sum_congr rfl fun ζ hζ => integral_indicator_kpCongruenceSet_root χ μF (hζ0 ζ hζ)
      (hζ1 ζ hζ) (hη _ (Units.ext (by simp [hζmem ζ hζ]))) (j + 1)]
    rw [Finset.sum_const, hZcard, nsmul_eq_mul]
  calc ∑' i : ℕ, ∫ y, (kpRootCongruenceSet ϖ n (i + 1)).indicator
          (kpInverseCharacterFunction χ) y ∂μF
      = ∫ y, ∑' i : ℕ, (kpRootCongruenceSet ϖ n (i + 1)).indicator
          (kpInverseCharacterFunction χ) y ∂μF :=
        integral_tsum_of_summable_integral_norm hBint hsum1
    _ = ∫ y, ∑' j : ℕ, ∑ ζ ∈ Polynomial.nthRootsFinset n (1 : F),
          (kpCongruenceSet ϖ ζ (j + 1)).indicator (kpInverseCharacterFunction χ) y ∂μF :=
        integral_congr_ae (hae.mono fun y hy =>
          tsum_indicator_kpRootCongruenceSet_eq hϖ hζ₀ hn0 _ hy)
    _ = ∑' j : ℕ, ∫ y, ∑ ζ ∈ Polynomial.nthRootsFinset n (1 : F),
          (kpCongruenceSet ϖ ζ (j + 1)).indicator (kpInverseCharacterFunction χ) y ∂μF :=
        (integral_tsum_of_summable_integral_norm hUsumint hsum3).symm
    _ = ∑' j : ℕ, (n : ℂ) * ∫ y, (kpCongruenceSet ϖ 1 (j + 1)).indicator
          (kpInverseCharacterFunction χ) y ∂μF := tsum_congr hstep4
    _ = _ := tsum_mul_left

end LocalIdentity

section Assembly

/-- The geometric sum over the levels from the conductor on: `(1 - r) ∑_{j ≥ 0, f ≤ j+1} r^{j+1} m
    = r^{max(f,1)} m`. -/
theorem one_sub_mul_tsum_ite_pow (r m : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (f : ℕ) :
    (1 - r) * ∑' j : ℕ, (if f ≤ j + 1 then r ^ (j + 1) * m else 0) = r ^ max f 1 * m := by
  set d := max f 1 - 1 with hd
  have hshift : ∀ k : ℕ, (if f ≤ k + d + 1 then r ^ (k + d + 1) * m else 0) =
      r ^ (d + 1) * m * r ^ k := by
    intro k
    rw [ite_eq_left (by omega)]
    ring
  have hsumm : Summable fun j : ℕ => (if f ≤ j + 1 then r ^ (j + 1) * m else 0) := by
    rw [← summable_nat_add_iff d]
    simp only [hshift]
    exact (summable_geometric_of_lt_one hr0 hr1).mul_left _
  rw [← hsumm.sum_add_tsum_nat_add d]
  have h0 : ∑ i ∈ Finset.range d, (if f ≤ i + 1 then r ^ (i + 1) * m else 0) = 0 :=
    Finset.sum_eq_zero fun i hi => ite_eq_right (fun h => by
      have := Finset.mem_range.mp hi
      omega)
  rw [h0, zero_add]
  simp only [hshift]
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
  have : max f 1 = d + 1 := by omega
  rw [this]
  field_simp [show (1 - r) ≠ 0 by linarith]

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {ϖ : Fˣ} (hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ) {n : ℕ}
  (χ : Fˣ →* ℂˣ)
  [MeasurableSpace F] [BorelSpace F] (μF : Measure F) [μF.IsAddHaarMeasure]

local notation "𝒱" => ValuativeRel.valuation F
local notation "absF" => LocalField.residueNormalizedAbsoluteValue F

include hϖ in
omit [MeasurableSpace F] [BorelSpace F] in
/-- On the `n`-th powers in `1 + ϖ^i 𝒪`, the weight `G_χ` is identically `1` exactly when `χ` is
    trivial on their `n`-th roots. -/
theorem forall_kpPowerClassWeight_eq_one_iff (hn0 : n ≠ 0) (hη : ∀ ζ : Fˣ, ζ ^ n = 1 → χ ζ = 1)
    {i : ℕ} (hi : 1 ≤ i) :
    (∀ p ∈ kpPowerUnitSet ϖ n i, kpPowerClassWeight n χ p = 1) ↔
      ∀ g ∈ kpRootLevelSubgroup n i, χ g = 1 := by
  have hval : ∀ b ∈ kpRootLevelSubgroup (F := F) n i,
      kpPowerClassWeight n χ ((b ^ n : Fˣ) : F) = (((χ b)⁻¹ : ℂˣ) : ℂ) := by
    intro b hb
    have hb1 : 𝒱 (b : F) = 1 := valuation_eq_one_of_mem_kpRootCongruenceSet hϖ hn0 hi
      ((mem_kpRootLevelSubgroup_iff hϖ hn0 hi b).mp hb)
    have habs : absF (b : F) = 1 := LocalField.residueNormalizedAbsoluteValue_unit F b
      ((Valuation.mem_unitGroup_iff _ _ _).mpr hb1)
    rw [Units.val_pow_eq_pow_val, kpPowerClassWeight_pow χ hn0 hη b, habs]
    simp
  constructor
  · intro h g hg
    have h1 := h _ ((pow_mem_kpPowerUnitSet_iff hϖ hn0 hi g).mpr hg)
    rw [hval g hg] at h1
    exact inv_eq_one.mp (Units.ext h1)
  · intro h p hp
    obtain ⟨b, hb, rfl⟩ := exists_pow_eq_of_mem_kpPowerUnitSet hϖ hn0 hi hp
    rw [hval b hb, h b hb, inv_one, Units.val_one]

include hϖ in
/-- `∫_{K_i} G_χ = (|n| / n) ∫_{B_i} χ⁻¹` for `i ≥ 1`. -/
theorem integral_indicator_kpPowerUnitSet_eq {ζ₀ : F} (hζ₀ : IsPrimitiveRoot ζ₀ n)
    (hn : (n : F) ≠ 0) (hη : ∀ ζ : Fˣ, ζ ^ n = 1 → χ ζ = 1) {i : ℕ} (hi : 1 ≤ i) :
    ∫ p, (kpPowerUnitSet ϖ n i).indicator (kpPowerClassWeight n χ) p ∂μF =
      ((absF (n : F) / n : ℝ) : ℂ) *
        ∫ y, (kpRootCongruenceSet ϖ n i).indicator (kpInverseCharacterFunction χ) y ∂μF := by
  classical
  have hn0 : n ≠ 0 := fun h => hn (by rw [h, Nat.cast_zero])
  have : NeZero n := ⟨hn0⟩
  rw [integral_indicator_kpPowerUnitSet hϖ hn χ hη μF i hi,
    integral_indicator_kpRootCongruenceSet hϖ χ μF hn0 hi]
  by_cases h : ∀ g ∈ kpRootLevelSubgroup (F := F) n i, χ g = 1
  · rw [ite_eq_left ((forall_kpPowerClassWeight_eq_one_iff hϖ χ hn0 hη hi).mpr h),
      ite_eq_left h]
    have hidx := measureReal_kpPowerUnitSet_mul hϖ μF hn hζ₀.card_rootsOfUnity hi
    have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
    have hK : μF.real (kpPowerUnitSet ϖ n i) =
        absF (n : F) / n * μF.real (kpRootCongruenceSet ϖ n i) := by
      field_simp
      linear_combination hidx
    rw [hK]
    push_cast
    ring
  · rw [ite_eq_right (fun h' => h ((forall_kpPowerClassWeight_eq_one_iff hϖ χ hn0 hη hi).mp h')),
      ite_eq_right h, mul_zero]

include hϖ in
/-- `∑_{i ≥ 1} ∫_{K_i} G_χ = |n| ∑_{j ≥ 1} ∫_{1 + ϖ^j 𝒪} χ⁻¹`. -/
theorem tsum_integral_kpPowerUnitSet {ζ₀ : F} (hζ₀ : IsPrimitiveRoot ζ₀ n) (hn : (n : F) ≠ 0)
    (hχ : Continuous χ) (hη : ∀ ζ : Fˣ, ζ ^ n = 1 → χ ζ = 1) :
    ∑' k : ℕ, ∫ p, (kpPowerUnitSet ϖ n (k + 1)).indicator (kpPowerClassWeight n χ) p ∂μF =
      (absF (n : F) : ℂ) * ∑' j : ℕ, ∫ y, (kpCongruenceSet ϖ 1 (j + 1)).indicator
        (kpInverseCharacterFunction χ) y ∂μF := by
  have hn0 : n ≠ 0 := fun h => hn (by rw [h, Nat.cast_zero])
  rw [tsum_congr fun k => integral_indicator_kpPowerUnitSet_eq hϖ χ μF hζ₀ hn hη (by omega),
    tsum_mul_left, tsum_integral_kpRootCongruenceSet hϖ χ μF hζ₀ hn hχ hη]
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn0
  push_cast
  field_simp

include hϖ in
open Classical in
/-- `(1 - |ϖ|) ∑_{j ≥ 1} ∫_{1 + ϖ^j 𝒪} χ⁻¹ = |ϖ|^{max(f,1)} μ(𝒪)`, `f` the conductor of `χ`. -/
theorem one_sub_mul_tsum_integral_kpCongruenceSet (hχ : Continuous χ) :
    (1 - (absF ϖ : ℂ)) * ∑' j : ℕ, ∫ y, (kpCongruenceSet ϖ 1 (j + 1)).indicator
        (kpInverseCharacterFunction χ) y ∂μF =
      ((absF ϖ ^ max ((LocalFieldData.ofInstances F).multiplicativeConductor ⟨χ, hχ⟩) 1 *
        μF.real (uniformizerBall ϖ 0) : ℝ) : ℂ) := by
  set f := (LocalFieldData.ofInstances F).multiplicativeConductor ⟨χ, hχ⟩ with hf
  have hterm : ∀ j : ℕ, ∫ y, (kpCongruenceSet ϖ 1 (j + 1)).indicator
      (kpInverseCharacterFunction χ) y ∂μF =
        (((if f ≤ j + 1 then absF ϖ ^ (j + 1) * μF.real (uniformizerBall ϖ 0) else 0 : ℝ)) : ℂ) := by
    intro j
    rw [integral_indicator_kpCongruenceSet_one hϖ χ μF (by omega : 1 ≤ j + 1),
      measureReal_kpCongruenceSet, zpow_natCast]
    have hiff : (∀ g ∈ (LocalFieldData.ofInstances F).principalUnits (j + 1), χ g = 1) ↔
        f ≤ j + 1 :=
      (LocalFieldData.ofInstances F).multiplicativeTrivialAt_iff_conductor_le ⟨χ, hχ⟩ (j + 1)
    by_cases h : f ≤ j + 1
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h, Complex.ofReal_zero]
  rw [tsum_congr hterm, ← Complex.ofReal_tsum]
  have hreal := one_sub_mul_tsum_ite_pow (absF ϖ) (μF.real (uniformizerBall ϖ 0))
    (residueAbs_uniformizer_pos (ϖ := ϖ)).le (residueAbs_uniformizer_lt_one hϖ) f
  rw [← hreal]
  push_cast
  ring

include hϖ in
/-- **The measure identity of the rank-one composite.**
    `(1 - |ϖ|) ∑_{i ≥ 1} ∫_{K_i} G_χ = |n| |ϖ|^{max(f,1)} μ(𝒪)`, where `K_i` is the set of `n`-th
    powers in `1 + ϖ^i 𝒪` and `f` is the conductor of `χ`. -/
theorem one_sub_mul_tsum_integral_kpPowerUnitSet {ζ₀ : F} (hζ₀ : IsPrimitiveRoot ζ₀ n)
    (hn : (n : F) ≠ 0) (hχ : Continuous χ) (hη : ∀ ζ : Fˣ, ζ ^ n = 1 → χ ζ = 1) :
    (1 - (absF ϖ : ℂ)) * ∑' k : ℕ, ∫ p, (kpPowerUnitSet ϖ n (k + 1)).indicator
        (kpPowerClassWeight n χ) p ∂μF =
      ((absF (n : F) * (absF ϖ ^ max ((LocalFieldData.ofInstances F).multiplicativeConductor
        ⟨χ, hχ⟩) 1 * μF.real (uniformizerBall ϖ 0)) : ℝ) : ℂ) := by
  rw [tsum_integral_kpPowerUnitSet hϖ χ μF hζ₀ hn hχ hη, mul_left_comm,
    one_sub_mul_tsum_integral_kpCongruenceSet hϖ χ μF hχ]
  push_cast
  ring

end Assembly

end Langlands.KazhdanPatterson
