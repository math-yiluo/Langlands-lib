import Langlands.Covering.KazhdanPatterson.KPCartanCompression
import Langlands.Covering.KazhdanPatterson.KPAbsoluteTorusCharacter
import Langlands.BaseChange.GeneralLinearSchwartzWeightsCartan

/-! # The Borel normalization and the linear minor weight -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection)
open BaseChange ProductLeviChamber
open scoped NNReal

attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear (m + 1) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

local notation "I" => Fin (m + 1 - 1)
local notation "B₀" => BlockShape.singletons (m + 1)
local notation "ϖ" => LocalFieldData.uniformizerUnit (LocalFieldData.ofInstances F)
local notation "A" => LocalField.residueNormalizedAbsoluteValue F

private theorem abs_unit_eq (u : Fˣ) : (LocalFieldData.ofInstances F).normalizedAbs (u : F) = A u := by
  rw [(LocalFieldData.ofInstances F).normalizedAbs_of_ne_zero u.ne_zero,
    LocalField.residueNormalizedAbsoluteValue_of_ne_zero F u.ne_zero]
  change (LocalField.residueCardinality F : ℝ) ^ (-(-WithZero.log _)) = _
  rw [neg_neg]
  rfl

private theorem abs_uniformizer_lt : A (ϖ : F) < 1 := by
  let L := LocalFieldData.ofInstances F
  have hcard : (1 : ℝ) < (L.residueCardinality : ℝ) := by exact_mod_cast L.residueCardinality_gt_one
  rw [← abs_unit_eq, L.uniformizerUnit_val, L.normalizedAbs_uniformizer, zpow_neg_one]
  exact inv_lt_one_of_one_lt₀ hcard

/-- Diagonal entries of the positive Cartan lattice, in order of increasing norm. -/
def kpCartanEntries (d : I → ℕ) (j : Fin (m + 1)) : Fˣ :=
  ϖ ^ ((n • ∑ i, d i • fund (m + 1) (i.val + 1)) j)

theorem projection_kpPositiveCartan (d : I → ℕ) :
    projection σ (kpPositiveCartan σ (.ofAdd d)) = diagonalUnits (kpCartanEntries (F := F) (n := n) d) := by
  change projection σ (kpCartanLattice σ (.ofAdd (fun i => (d i : ℤ)))) =
    GeneralLinear.Iwasawa.torus (ϖ) (n • ∑ i, d i • fund (m + 1) (i.val + 1))
  rw [projection_kpCartanLattice, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [natCast_zsmul, smul_smul, smul_smul, mul_comm]

theorem monotone_abs_kpCartanEntries (d : I → ℕ) :
    Monotone fun j => A (kpCartanEntries (F := F) (n := n) d j : F) := by
  have ht := antitone_nsmul (StrictCartanBound.antitone_sum_fund d Finset.univ) n
  intro i j hij
  simp only [kpCartanEntries, Units.val_zpow_eq_zpow_val, map_zpow₀]
  exact zpow_le_zpow_right_of_le_one₀ (AbsoluteValue.pos _ (ϖ).ne_zero)
    abs_uniformizer_lt.le (ht hij)

private theorem rootProduct_eq (t : Fin (m + 1) → Fˣ) :
    ((GeneralLinear.upperRootProduct F 1 t : ℝ≥0) : ℝ) =
    ∏ i, ∏ j ∈ Finset.Ioi i, A (t i) / A (t j) := by
  classical
  let f := fun i j => A (t i) / A (t j)
  have he : ∏ i, ∏ j ∈ Finset.Ioi i, f i j =
      ∏ p : Fin (m + 1) × Fin (m + 1), if p.1 < p.2 then f p.1 p.2 else 1 := by
    rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_filter]
    congr 1
    ext j
    simp
  rw [GeneralLinear.upperRootProduct_one, Units.coe_prod, NNReal.coe_prod, he, ← Finset.prod_filter]
  rw [Finset.prod_subtype (Finset.univ.filter fun p : Fin (m + 1) × Fin (m + 1) => p.1 < p.2)
    (p := fun p : Fin (m + 1) × Fin (m + 1) => p.1 < p.2) (fun p => by simp)
    (fun p => f p.1 p.2)]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [Units.val_div_eq_div_val, NNReal.coe_div, LocalFieldData.normalizedAbsUnits_coe,
    LocalFieldData.normalizedAbsUnits_coe, abs_unit_eq, abs_unit_eq]

/-- The inverse squared norm of the normalizer is the product over positive roots. -/
theorem kpCartanNormalizer_inv_sq (d : I → ℕ) :
    ‖(kpCartanNormalizer σ D hn (.ofAdd d) : ℂ)‖⁻¹ ^ 2 =
      ∏ i, ∏ j ∈ Finset.Ioi i, A (kpCartanEntries (F := F) (n := n) d i) / A (kpCartanEntries (F := F) (n := n) d j) := by
  let := D.topology
  let := D.isTopologicalGroup
  let := LocalFieldTopology.generalLinear_locallyCompactSpace F (m + 1)
  let := D.locallyCompactSpace
  let T := kpParabolicTriple σ D hn B₀
  let l : T.M := kpPositiveCartanTorus σ (.ofAdd d)
  have ht : (T.modulus l : ℝ≥0) = GeneralLinear.upperRootProduct F 1 (kpCartanEntries (F := F) (n := n) d) :=
    kpTorusModulus_eq hn l _ (congrArg Units.val (projection_kpPositiveCartan σ d))
  change ‖(T.inverseHalfModulus l : ℂ)‖⁻¹ ^ 2 = _
  rw [T.inverseHalfModulus_apply, norm_inv, inv_inv, Complex.norm_real,
    Real.norm_of_nonneg (NNReal.coe_nonneg _), ← NNReal.coe_pow, NNReal.sq_sqrt, ht, rootProduct_eq]

/-- Strict growth in every fundamental direction of the positive lattice. -/
theorem one_lt_kpCartanNormalizer_sq (k : I) :
    1 < ‖(kpCartanNormalizer σ D hn (.ofAdd (Pi.single k 1)) : ℂ)‖ ^ 2 := by
  let d : I → ℕ := Pi.single k 1
  let f := fun i => A (kpCartanEntries (F := F) (n := n) d i)
  have hp (i) : 0 < f i := AbsoluteValue.pos _ (Units.ne_zero _)
  have hm : Monotone f := monotone_abs_kpCartanEntries d
  let x : Fin (m + 1) := ⟨k.val, by omega⟩
  let y : Fin (m + 1) := ⟨k.val + 1, by omega⟩
  have hxy : x < y := Nat.lt_succ_self _
  have hs : f x < f y := by
    have he : (∑ i, d i • fund (m + 1) (i.val + 1)) = fund (m + 1) (k.val + 1) := by
      rw [Finset.sum_eq_single k]
      · simp [d]
      · intro i _ hi
        simp [d, Pi.single_eq_of_ne hi]
      · simp
    have hpos : 0 < n := Nat.pos_of_ne_zero (fun e => hn (by rw [e, Nat.cast_zero]))
    simp only [f, kpCartanEntries, he]
    simp only [Pi.smul_apply, nsmul_eq_mul, fund, x, y,
      Nat.lt_succ_self, lt_self_iff_false, ite_true, ite_false, mul_one, mul_zero, zpow_zero,
      zpow_natCast, Units.val_pow_eq_pow_val, Units.val_one, map_one, map_pow]
    exact pow_lt_one₀ (AbsoluteValue.nonneg _ _) (abs_uniformizer_lt (F := F)) hpos.ne'
  have hle (i j) (h : j ∈ Finset.Ioi i) : f i / f j ≤ 1 :=
    (div_le_one (hp j)).mpr (hm (Finset.mem_Ioi.mp h).le)
  have hb : ∏ i, ∏ j ∈ Finset.Ioi i, f i / f j < 1 := by
    conv_rhs => rw [← Finset.prod_const_one (s := (Finset.univ : Finset (Fin (m + 1))))]
    refine Finset.prod_lt_prod₀ (fun i _ => Finset.prod_pos fun j _ => div_pos (hp i) (hp j))
      (fun i _ => Finset.prod_le_one₀ (fun j _ => (div_pos (hp i) (hp j)).le) (hle i))
      ⟨x, Finset.mem_univ _, ?_⟩
    conv_rhs => rw [← Finset.prod_const_one (s := Finset.Ioi x)]
    exact Finset.prod_lt_prod₀ (fun j _ => div_pos (hp x) (hp j)) (hle x)
      ⟨y, Finset.mem_Ioi.mpr hxy, (div_lt_one (hp y)).mpr hs⟩
  have hz : 0 < ‖(kpCartanNormalizer σ D hn (.ofAdd d) : ℂ)‖ := norm_pos_iff.mpr (Units.ne_zero _)
  apply (inv_lt_one₀ (pow_pos hz 2)).mp
  rw [← inv_pow, kpCartanNormalizer_inv_sq]
  exact hb

/-- Scalar translation preserves the root ratios, so the minor weight still dominates
the reciprocal of the positive Cartan normalizer. -/
theorem kpCartanNormalizer_inv_le_minorSphericalWeight (d : I → ℕ) (z : Fˣ) :
    ‖(kpCartanNormalizer σ D hn (.ofAdd d) : ℂ)‖⁻¹ ≤
      minorSphericalWeight F (m + 1)
        (projection σ (kpPositiveCartan σ (.ofAdd d)) * GeneralLinear.scalar z) := by
  rw [projection_kpPositiveCartan, ← diagonalUnits_const_eq_scalar, ← map_mul]
  let a := kpCartanEntries (F := F) (n := n) d
  have hmono : Monotone fun i => A ((a i * z : Fˣ) : F) := by
    intro i j hij
    simp only [Units.val_mul, map_mul]
    exact mul_le_mul_of_nonneg_right
      (monotone_abs_kpCartanEntries (F := F) (n := n) d hij) (AbsoluteValue.nonneg _ _)
  refine le_of_sq_le_sq ?_ (minorSphericalWeight_pos _).le
  rw [kpCartanNormalizer_inv_sq]
  refine le_trans (le_of_eq ?_) (prod_div_le_minorSphericalWeight_sq
    (Nat.succ_pos m) (fun i => a i * z) hmono)
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  rw [Units.val_mul, Units.val_mul, map_mul, map_mul,
    mul_div_mul_right _ _ (AbsoluteValue.pos A z.ne_zero).ne']

end Langlands.KazhdanPatterson
