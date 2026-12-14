import Langlands.Covering.KazhdanPatterson.KPTraceUnitRootSums
import Langlands.Covering.KazhdanPatterson.KPUnitHeckeOdd

/-! # The star sign at a power with unit Weyl discriminant -/

noncomputable section

namespace Langlands.KazhdanPatterson

open BaseChange LocalField ValuativeRel JacquetLanglands
open GeneralLinear.Iwasawa (diagonalUnits diagonalUnits_val)
open GeneralLinearGroup (integralSubgroup mem_integralSubgroup)
open scoped NNReal
open private kpStarSign_eq_one_of_split exists_diagonalUnits_of_regular_pow
  base_norm_eq_one_iff from Langlands.Covering.KazhdanPatterson.KPCoprimePowerStarSign
open private diagonal_bound from Langlands.Covering.KazhdanPatterson.KPTraceUnitRootSums
open private residueNormalizedAbsoluteValue_eq_iff_norm_eq from
  Langlands.Covering.KazhdanPatterson.KPCoprimePowerDiscriminant

private theorem unit_pow_sub {E : Type} [NormedField E] [IsUltrametricDist E]
    {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (n : ℕ) : ‖x ^ n - y ^ n‖ ≤ ‖x - y‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show x ^ (n + 1) - y ^ (n + 1) = x * (x ^ n - y ^ n) + (x - y) * y ^ n by ring]
    apply le_trans (IsUltrametricDist.norm_add_le_max _ _)
    rw [norm_mul, norm_mul, norm_pow, hx, hy, one_pow, one_mul, mul_one]
    exact max_le ih le_rfl

private theorem unit_sums {E : Type} [NormedField E] [IsUltrametricDist E]
    {r n : ℕ} (he : Even n) (h₂ : ‖(2 : E)‖ = 1) (d : Fin r → Eˣ)
    (hu : ∀ i, ‖(d i : E)‖ = 1)
    (hp : (∏ p ∈ (Finset.univ : Finset (Fin r)).offDiag,
      ‖1 - (d p.1 : E) ^ n / (d p.2 : E) ^ n‖₊) = 1) :
    HasUnitPairwiseSums fun i => (d i : E) := by
  have hall := (Finset.prod_eq_one_iff_of_le_one (s := (Finset.univ : Finset (Fin r)).offDiag)
      (f := fun p => ‖1 - (d p.1 : E) ^ n / (d p.2 : E) ^ n‖₊) (by
    intro p _
    apply NNReal.coe_le_coe.mp
    rw [sub_eq_add_neg, coe_nnnorm]
    refine le_trans (IsUltrametricDist.norm_add_le_max _ _) ?_
    simp [norm_div, norm_pow, hu])).mp hp
  intro i j
  by_cases hij : i = j
  · subst j; rw [← two_mul, norm_mul, h₂, hu, one_mul]
  have h := congrArg NNReal.toReal (hall (j, i) (by simp [Ne.symm hij]))
  change ‖1 - (d j : E) ^ n / (d i : E) ^ n‖ = 1 at h
  rw [← div_self (pow_ne_zero n (d i).ne_zero), ← sub_div, norm_div, norm_pow, hu, one_pow, div_one] at h
  have hle := unit_pow_sub (hu i) (show ‖-(d j : E)‖ = 1 by rw [norm_neg, hu]) n
  rw [he.neg_pow, sub_neg_eq_add, h] at hle
  exact le_antisymm ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hu i).le (hu j).le)) hle

/-- An integral element with regular even power of unit Weyl factor has trivial sign. -/
def KPWeylUnitStarSign (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [NeZero (2 : F)] (r n : ℕ) : Prop :=
  Even n → valuation F (2 : F) = 1 → ∀ g ∈ integralSubgroup (Fin r) 𝒪[F],
    IsRegularSemisimple (g ^ n) → kpWeylDiscriminantFactor (g ^ n) = 1 → kpStarSign g = 1

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [NeZero (2 : F)] {r n : ℕ}
private local instance : NontriviallyNormedField F := LocalGalois.localNormedField F

set_option maxHeartbeats 600000 in
theorem kpWeylUnitStarSign : KPWeylUnitStarSign F r n := by
  intro he h₂ g hK hreg hw
  obtain ⟨hg, hi⟩ := (mem_integralSubgroup _ _ _).mp hK
  classical
  let E := (g ^ n).val.charpoly.SplittingField
  let := FiniteExtension.normedField F E
  let := FiniteExtension.normedAlgebra F E
  let := FiniteExtension.ultrametric F E
  let φ : GeneralLinear r F →* GeneralLinear r E := Matrix.GeneralLinearGroup.map (algebraMap F E)
  obtain ⟨h, d, hd⟩ := exists_diagonalUnits_of_regular_pow g hreg
  change h⁻¹ * φ g * h = diagonalUnits d at hd
  have hbd (a : GeneralLinear r F) (ha : ∀ i j, valuation F (a.val i j) ≤ 1) (i j : Fin r) :
      ‖(φ a).val i j‖ ≤ 1 := by
    change ‖algebraMap F E (a.val i j)‖ ≤ 1
    rw [norm_algebraMap', ← norm_one (α := F), LocalGalois.localNormedField_le, map_one]
    exact ha i j
  have hinv : h⁻¹ * φ g⁻¹ * h = diagonalUnits d⁻¹ := by
    rw [map_inv, map_inv, ← hd, mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc]
  have hu (i : Fin r) : ‖(d i : E)‖ = 1 := by
    refine le_antisymm (diagonal_bound _ h d hd (hbd g hg) i) ?_
    have hb := diagonal_bound _ h _ hinv (hbd g⁻¹ hi) i
    rw [Pi.inv_apply, Units.val_inv_eq_inv_val, norm_inv, inv_le_one₀ (norm_pos_iff.mpr (d i).ne_zero)] at hb
    exact hb
  have hpow : h⁻¹ * φ (g ^ n) * h = diagonalUnits (d ^ n) := by
    rw [map_pow φ, map_pow diagonalUnits, ← hd]
    simpa only [inv_inv] using (conj_pow (a := h⁻¹) (b := φ g) (i := n)).symm
  apply kpStarSign_eq_one_of_split g h₂ h d hd
  apply unit_sums he _ d hu
  · apply NNReal.eq
    have hD : ‖algebraMap F E (weylDiscriminant (g ^ n))‖ = 1 := by
      rw [norm_algebraMap', ← norm_one (α := F), ← residueNormalizedAbsoluteValue_eq_iff_norm_eq, map_one]
      unfold kpWeylDiscriminantFactor at hw
      exact Real.sqrt_eq_one.mp hw
    rw [map_weylDiscriminant_eq_prod_of_conj (algebraMap F E) _ h (d ^ n) hpow, norm_prod] at hD
    simpa only [NNReal.coe_prod, coe_nnnorm, NNReal.coe_one, Pi.pow_apply,
      Units.val_pow_eq_pow_val] using hD
  · rw [← map_ofNat (algebraMap F E), norm_algebraMap', (base_norm_eq_one_iff _).mpr h₂]

end Langlands.KazhdanPatterson
