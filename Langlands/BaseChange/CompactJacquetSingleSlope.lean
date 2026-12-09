import Langlands.BaseChange.AuxiliaryInducingCharacter
import Langlands.BaseChange.AuxiliaryTransferInvariance
import Langlands.BaseChange.CompactJacquetSlopeOrders

/-! # The single-slope locus is clopen -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open GeneralLinear ValuativeRel

universe u

variable {F : Type u} [Field F] [ValuativeRel F]

private theorem hasUnitRoots_scalar_mul {n : ℕ} (z : Fˣ)
    (hz : valuation F (z : F) = 1) (g : GeneralLinear n F) :
    HasUnitRoots (GeneralLinear.scalar z * g).val.charpoly ↔ HasUnitRoots g.val.charpoly := by
  have hg : (GeneralLinear.scalar z * g).val = (z : F) • g.val := by
    rw [Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
      ← Matrix.smul_eq_diagonal_mul]
  rw [hg, AuxiliaryTransfer.charpoly_smul_eq_scaleRoots z.ne_zero]
  simp only [HasUnitRoots, Valuation.mem_integer_iff, Polynomial.coeff_scaleRoots,
    map_mul, map_pow, hz, one_pow, mul_one]

/-- The single-slope locus is invariant under conjugation. -/
theorem mem_compactJacquetSingleSlopeSet_conj_iff {n : ℕ} (s g : GeneralLinear n F) :
    s⁻¹ * g * s ∈ compactJacquetSingleSlopeSet n ↔ g ∈ compactJacquetSingleSlopeSet n :=
  exists_congr fun a => mem_compactSlopeSet_conj_iff a⁻¹ n s g

variable [TopologicalSpace F]

/-- In positive rank the determinant supplies the scalar for the equal-slope test. -/
theorem mem_compactJacquetSingleSlopeSet_iff [IsNonarchimedeanLocalField F]
    {n : ℕ} (hn : 0 < n) (g : GeneralLinear n F) :
    g ∈ compactJacquetSingleSlopeSet n ↔ g ∈ compactSlopeSet n (determinant g)⁻¹ n := by
  refine ⟨?_, fun hg => ⟨determinant g, hg⟩⟩
  rintro ⟨a, ha⟩
  let T := LocalFieldData.ofInstances F
  let w := determinant g
  have haInv : T.ord (↑a⁻¹ : F) = -T.ord (a : F) := by
    rw [Units.val_inv_eq_inv_val, T.ord_inv]
  have horder := determinantOrder_of_mem_compactSlopeSet haInv ha
  rw [mul_comm (T.ord (a : F))] at horder
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  have hEq : T.ord (w : F) = T.ord (a : F) := mul_left_cancel₀ hn' horder
  have hval : valuation F (w : F) = valuation F (a : F) := by
    apply (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F).injective
    change T.discreteValuation (w : F) = T.discreteValuation (a : F)
    have hlog := congrArg Neg.neg hEq
    simp only [LocalFieldData.ord, neg_neg] at hlog
    simpa only [WithZero.exp_log (T.discreteValuation.ne_zero_iff.mpr w.ne_zero),
      WithZero.exp_log (T.discreteValuation.ne_zero_iff.mpr a.ne_zero)]
      using congrArg WithZero.exp hlog
  have hunit : valuation F (↑(w⁻¹ * a) : F) = 1 := by
    rw [Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀, hval,
      inv_mul_cancel₀ ((valuation F).ne_zero_iff.mpr a.ne_zero)]
  have hm : GeneralLinear.scalar w⁻¹ * g ^ n =
      GeneralLinear.scalar (w⁻¹ * a) * (GeneralLinear.scalar a⁻¹ * g ^ n) := by
    rw [← mul_assoc, ← map_mul]
    simp [mul_assoc]
  change HasUnitRoots (GeneralLinear.scalar w⁻¹ * g ^ n).val.charpoly
  rw [hm, hasUnitRoots_scalar_mul _ hunit]
  exact ha

/-- In every positive rank the locus of equal eigenvalue valuations is clopen. -/
def CompactJacquetSingleSlopeClopenStatement [IsNonarchimedeanLocalField F] : Prop :=
  ∀ n : ℕ, IsClopen (compactJacquetSingleSlopeSet (F := F) (n + 1))

theorem compactJacquetSingleSlopeClopen [IsNonarchimedeanLocalField F] :
    CompactJacquetSingleSlopeClopenStatement (F := F) := by
  intro n
  let q (g : GeneralLinear (n + 1) F) := GeneralLinear.scalar (determinant g)⁻¹ * g ^ (n + 1)
  have hq : Continuous q :=
    (ResidueRigidity.continuous_scalar.comp
      (Matrix.GeneralLinearGroup.continuous_det.inv)).mul (continuous_pow _)
  have he : compactJacquetSingleSlopeSet (n + 1) = q ⁻¹' compactSlopeSet (n + 1) 1 1 := by
    ext g
    rw [mem_compactJacquetSingleSlopeSet_iff (Nat.succ_pos n)]
    change HasUnitRoots (q g).val.charpoly ↔
      HasUnitRoots (GeneralLinear.scalar (1 : Fˣ) * (q g) ^ 1).val.charpoly
    simp
  rw [he]
  exact (isClopen_compactSlopeSet (n + 1) (1 : Fˣ) 1).preimage hq

end Langlands.BaseChange
