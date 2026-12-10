import Langlands.AllField.Group.GL.BlockModulusHaarProof
import Langlands.AllField.Group.GL.NormalizedCharacterSupplement
import Langlands.BaseChange.ParahoricOrderSliceRadicalTerm

/-! # The constant-term weight as a function of block orders -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open GeneralLinear
open scoped NNReal

universe u

variable {n : ℕ} (B : BlockShape n)

/-- The positive square root of the residue power in the order-slice constant term. -/
def parahoricOrderSliceOrderWeight (q : ℕ) (d : Fin B.length → ℤ) : ℂ :=
  (Real.sqrt ((q : ℝ) ^ (∑ i, ((n : ℤ) - B.size i) * d i)) : ℂ)

private theorem sum_upperPair_orders (d : Fin B.length → ℤ) :
    (∑ ij : B.UpperPair, (d ij.val.1 * (B.size ij.val.2 : ℤ) +
      d ij.val.2 * (B.size ij.val.1 : ℤ))) = ∑ i, ((n : ℤ) - B.size i) * d i := by
  classical
  let f (i j : Fin B.length) := d i * (B.size j : ℤ)
  let s := Finset.univ.filter (fun ij : Fin B.length × Fin B.length => ij.1 < ij.2)
  change (∑ ij : B.UpperPair, (f ij.val.1 ij.val.2 + f ij.val.2 ij.val.1)) = _
  rw [← Finset.sum_subtype s (by simp [s]) (fun ij => f ij.1 ij.2 + f ij.2 ij.1)]
  simp only [s, Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product]
  calc
    (∑ i, ∑ j, if i < j then f i j + f j i else 0) =
        (∑ i, ∑ j, if i < j then f i j else 0) +
          (∑ i, ∑ j, if i < j then f j i else 0) := by
      simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        by_cases hij : i < j <;> simp [hij]
    _ = ∑ i, ∑ j, if j ≠ i then f i j else 0 := by
      rw [Finset.sum_comm (f := fun i j => if i < j then f j i else 0), ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rcases lt_trichotomy i j with hij | rfl | hji
        · simp [hij, hij.ne', hij.not_gt]
        · simp
        · simp [hji, hji.ne, hji.not_gt]
    _ = _ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_filter]
      have hfilter : Finset.univ.filter (fun j : Fin B.length => j ≠ i) = Finset.univ.erase i := by
        ext j
        simp
      rw [hfilter]
      change (∑ j ∈ Finset.univ.erase i, d i * (B.size j : ℤ)) = _
      rw [← Finset.mul_sum, ← Nat.cast_sum]
      have hsize := Finset.sum_erase_add Finset.univ B.size (Finset.mem_univ i)
      rw [B.sum_eq] at hsize
      have hcast : ((∑ j ∈ Finset.univ.erase i, B.size j : ℕ) : ℤ) = (n : ℤ) - B.size i := by
        exact eq_sub_of_add_eq (by exact_mod_cast hsize)
      rw [hcast, mul_comm]

private theorem real_zpow_sum {ι : Type*} (s : Finset ι) (d : ι → ℤ)
    {q : ℝ} (hq : q ≠ 0) : (∏ i ∈ s, q ^ d i) = q ^ (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add₀ hq]

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ}

local notation "T" => LocalFieldData.ofInstances F

private theorem residueAbsolute_eq_detNorm {r : ℕ} (g : GeneralLinear r F) :
    residueAbsoluteNNReal F g.val.det = ((T).determinantNorm r g : ℝ≥0) := by
  apply NNReal.coe_injective
  rw [(T).determinantNorm_eq_residue_pow]
  exact LocalField.residueNormalizedAbsoluteValue_of_ord_eq F
    (FML.ord_of_ne_zero F (determinant g).ne_zero)

/-- The radical Jacobian times the half modulus is the scalar determined
by the residue cardinality and the individual block orders. -/
def ParahoricOrderSliceLeviWeightStatement (B : BlockShape (m + 1)) : Prop :=
  ∀ ℓ : B.Levi F, parahoricOrderSliceLeviWeight B ℓ =
    parahoricOrderSliceOrderWeight B (T).residueCardinality (fun i => (T).ord (determinant (ℓ i) : F))

theorem parahoricOrderSliceLeviWeight_eq_orderWeight (B : BlockShape (m + 1)) :
    ParahoricOrderSliceLeviWeightStatement (F := F) B := by
  intro ℓ
  let q : ℝ := (T).residueCardinality
  let d (i : Fin B.length) := (T).ord (determinant (ℓ i) : F)
  let b (i j : Fin B.length) := d i * (B.size j : ℤ)
  have hq : 0 < q := Nat.cast_pos.mpr (lt_trans Nat.zero_lt_one (T).residueCardinality_gt_one)
  have hp (i j : Fin B.length) :
      (((T).determinantNorm (B.size i) (ℓ i) : ℝ≥0) : ℝ) ^ B.size j = q ^ (-b i j) := by
    rw [(T).determinantNorm_eq_residue_pow, ← zpow_natCast, ← zpow_mul]
    congr 1
    exact neg_mul _ _
  rw [parahoricOrderSliceLeviWeight, (T).leviHalfModulus_apply, Real.coe_sqrt, ← Complex.ofReal_mul]
  unfold parahoricOrderSliceOrderWeight
  congr 1
  apply (pow_left_inj₀ (mul_nonneg (Real.sqrt_nonneg _) (NNReal.coe_nonneg _))
    (Real.sqrt_nonneg _) (by decide : (2 : ℕ) ≠ 0)).mp
  rw [mul_pow, Real.sq_sqrt (NNReal.coe_nonneg _), Real.sq_sqrt (zpow_pos hq _).le,
    (T).leviModulus_eq_upperPair_prod, radicalLeftDeterminantAbs, NNReal.coe_inv,
    NNReal.coe_prod, NNReal.coe_prod, ← Finset.prod_inv_distrib, ← Finset.prod_pow,
    ← Finset.prod_mul_distrib]
  simp only [NNReal.coe_pow, NNReal.coe_div, residueAbsolute_eq_detNorm, hp]
  rw [← sum_upperPair_orders B d, ← real_zpow_sum Finset.univ _ hq.ne']
  refine Finset.prod_congr rfl fun ij _ => ?_
  rw [div_eq_mul_inv, ← zpow_neg, ← zpow_neg, neg_neg, neg_neg,
    ← zpow_natCast, ← zpow_mul, ← zpow_add₀ hq.ne', ← zpow_add₀ hq.ne']
  congr 1
  change -b ij.val.1 ij.val.2 + b ij.val.2 ij.val.1 + b ij.val.1 ij.val.2 * (2 : ℤ) = _
  change _ = b ij.val.1 ij.val.2 + b ij.val.2 ij.val.1
  ring

end Langlands.BaseChange
