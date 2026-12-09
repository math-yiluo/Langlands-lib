import Langlands.AllField.Representation.RankinSelberg.DeterminantSlices
import Langlands.BaseChange.CompactJacquetChamberCancellation
import Langlands.Group.GL.Blocks

/-! # The obtuse chamber cutoff for Jacquet traces -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open GeneralLinear
open scoped BigOperators

universe u

variable {n : ℕ} (B : BlockShape n)

/-- The mean order per coordinate of a tuple of block determinant orders. -/
def compactJacquetSlopeMean (d : Fin B.length → ℤ) : ℚ :=
  (∑ i, (d i : ℚ)) / n

/-- The order per coordinate of a block after removing the total mean order. -/
def compactJacquetCenteredSlope (d : Fin B.length → ℤ) (i : Fin B.length) : ℚ :=
  (d i : ℚ) / B.size i - compactJacquetSlopeMean B d

theorem blockSize_mul_compactJacquetCenteredSlope
    (d : Fin B.length → ℤ) (i : Fin B.length) :
    (B.size i : ℚ) * compactJacquetCenteredSlope B d i =
      (d i : ℚ) - B.size i * compactJacquetSlopeMean B d := by
  have hi : (B.size i : ℚ) ≠ 0 := by exact_mod_cast (B.positive i).ne'
  rw [compactJacquetCenteredSlope, mul_sub, mul_comm (B.size i : ℚ), div_mul_cancel₀ _ hi]

/-- The centered slopes have weighted sum zero, with the block sizes as weights. -/
theorem sum_blockSize_mul_compactJacquetCenteredSlope (hn : 0 < n) (d : Fin B.length → ℤ) :
    ∑ i, (B.size i : ℚ) * compactJacquetCenteredSlope B d i = 0 := by
  have h : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  simp_rw [blockSize_mul_compactJacquetCenteredSlope]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Nat.cast_sum, B.sum_eq,
    compactJacquetSlopeMean, mul_comm (n : ℚ), div_mul_cancel₀ _ h, sub_self]

/-- The obtuse chamber condition on block orders requires a positive weighted
centered sum at every strictly interior prefix. -/
def compactJacquetObtuseOrders : Set (Fin B.length → ℤ) :=
  {d | ∀ k : ℕ, 0 < k → k < B.length →
    0 < slopePartialSum (fun i => (B.size i : ℚ) * compactJacquetCenteredSlope B d i) k}

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The obtuse chamber condition pulled back to a tuple of coarse block determinants. -/
def compactJacquetObtuseDeterminants : Set (Fin B.length → Fˣ) :=
  (fun d i => (LocalFieldData.ofInstances F).ord (d i : F)) ⁻¹' compactJacquetObtuseOrders B

/-- The obtuse chamber condition on the coarse Levi. -/
def compactJacquetObtuseSet : Set (B.Levi F) :=
  (fun x i => determinant (x i)) ⁻¹' compactJacquetObtuseDeterminants B

/-- The obtuse chamber condition gives a clopen cutoff on the Levi. -/
def CompactJacquetObtuseSetClopenStatement : Prop :=
  IsClopen (compactJacquetObtuseSet (F := F) B)

theorem isClopen_compactJacquetObtuseSet : CompactJacquetObtuseSetClopenStatement (F := F) B := by
  let T := LocalFieldData.ofInstances F
  change IsClopen ((fun x : B.Levi F => fun i => T.ord (determinant (x i) : F)) ⁻¹'
    compactJacquetObtuseOrders B)
  refine (isClopen_discrete (compactJacquetObtuseOrders B)).preimage (continuous_pi fun i => ?_)
  exact (AllField.RankinSelberg.continuous_ord_units T).comp
    ((T.generalLinearDeterminant (B.size i)).continuous.comp (continuous_apply i))

end Langlands.BaseChange
