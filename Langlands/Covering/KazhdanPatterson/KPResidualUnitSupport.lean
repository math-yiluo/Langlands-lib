import Langlands.LocalField.IntegralMatrixReduction
import Langlands.Algebra.IrreducibleCharpoly
import Langlands.Covering.KazhdanPatterson.KPUnramifiedWeightShift

/-! # Integral orbital support for irreducible reduction -/

noncomputable section

namespace Langlands.KazhdanPatterson

open ValuativeRel AffineGeneric IntegralMatrixReduction _root_.Matrix GeneralLinearGroup
open GeneralLinear (determinant)

variable {F : Type*} [Field F] [ValuativeRel F] {d : ℕ}
local notation "v" => valuation F

/-- Normalize by an entry of largest absolute value. -/
theorem kpMatrixNormalize [NeZero d] (M : Matrix (Fin d) (Fin d) F) (h : M ≠ 0) :
    ∃ z : Fˣ, (∃ i j, M i j = (z : F)) ∧ IsIntegralMatrix ((z : F)⁻¹ • M) ∧
      reduce ((z : F)⁻¹ • M) ≠ 0 := by
  obtain ⟨⟨a,b⟩, -, hm⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin d × Fin d))
    (fun p => v (M p.1 p.2)) Finset.univ_nonempty
  have hm' (i j) : v (M i j) ≤ v (M a b) := hm (i,j) (Finset.mem_univ _)
  have hz : M a b ≠ 0 := by
    intro hz
    apply h
    ext i j
    exact (Valuation.zero_iff _).mp (le_antisymm ((hm' i j).trans (by rw [hz, map_zero])) zero_le)
  refine ⟨Units.mk0 _ hz, ⟨a,b,rfl⟩, ?_, ?_⟩
  · intro i j
    rw [Matrix.smul_apply, smul_eq_mul, map_mul, map_inv₀, Units.val_mk0]
    exact (inv_mul_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hz))).mpr (hm' i j)
  · intro he
    have he' := congrFun (congrFun he a) b
    change resOf (((M a b)⁻¹ • M) a b) = 0 at he'
    rw [Matrix.smul_apply, smul_eq_mul, inv_mul_cancel₀ hz, resOf_one] at he'
    exact one_ne_zero he'

/-- Every conjugator preserving integrality for a residually irreducible matrix
preserves it for every integral unit and has trivial full-order unramified weight. -/
def KPResidualUnitSupport (F : Type*) [Field F] [ValuativeRel F] (d : ℕ) : Prop :=
  ∀ (χ : Fˣ →* ℂˣ), χ.ker.index = d → (∀ z : Fˣ, valuation F (z : F) = 1 → χ z = 1) →
  ∀ g y : GeneralLinear d F, g ∈ integralSubgroup (Fin d) (valuation F).integer →
    Irreducible (reduce g.val).charpoly → y⁻¹ * g * y ∈ integralSubgroup (Fin d) (valuation F).integer →
    χ (determinant y) = 1 ∧ ∀ b : GeneralLinear d F,
      b ∈ integralSubgroup (Fin d) (valuation F).integer →
      y⁻¹ * b * y ∈ integralSubgroup (Fin d) (valuation F).integer

theorem kpResidualUnitSupport [NeZero d] : KPResidualUnitSupport F d := by
  intro χ hidx hunit g y hg hir hy
  have hne : y.val ≠ 0 := by
    intro he
    exact Matrix.GeneralLinearGroup.det_ne_zero y (by rw [he, Matrix.det_zero])
  obtain ⟨z, -, hM, hred⟩ := kpMatrixNormalize y.val hne
  let M := (z : F)⁻¹ • y.val
  have hgi : IsIntegralMatrix g.val := ((mem_integralSubgroup _ _ _).mp hg).1
  have hyi : IsIntegralMatrix (y⁻¹ * g * y).val := ((mem_integralSubgroup _ _ _).mp hy).1
  have hcomm : g.val * M = M * (y⁻¹ * g * y).val := by
    simp only [M, Matrix.mul_smul, Matrix.smul_mul, ← Units.val_mul, ← mul_assoc,
      mul_inv_cancel, one_mul]
  have hd : (reduce M).det ≠ 0 := by
    apply IrreducibleCharpoly.det_ne_zero_of_mul_eq_mul _ _ (reduce (y⁻¹ * g * y).val) hir _ hred
    rw [← reduce_mul hgi hM, ← reduce_mul hM hyi, hcomm]
  have hv : v M.det = 1 := valuation_det_eq_one hM hd
  constructor
  · have hn : M.det ≠ 0 := (Valuation.ne_zero_iff _).mp (by rw [hv]; exact one_ne_zero)
    have he : determinant y = z ^ d * Units.mk0 _ hn := by
      apply Units.ext
      rw [Matrix.GeneralLinearGroup.val_det_apply, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_mk0]
      simp only [M, Matrix.det_smul, Fintype.card_fin, ← mul_assoc, ← mul_pow,
        mul_inv_cancel₀ z.ne_zero, one_pow, one_mul]
    rw [he, map_mul, hunit (Units.mk0 _ hn) hv, mul_one, ← hidx]
    exact χ.ker.pow_index_mem z
  · have hMi : IsIntegralMatrix M⁻¹ := isIntegralMatrix_inv hM hd
    have aux (b : GeneralLinear d F) (hb : b ∈ integralSubgroup (Fin d) (valuation F).integer) : IsIntegralMatrix (y⁻¹ * b * y).val := by
      have hbi : IsIntegralMatrix b.val := ((mem_integralSubgroup _ _ _).mp hb).1
      have he : M⁻¹ * b.val * M = (y⁻¹ * b * y).val := by
        have he : b.val * M = M * (y⁻¹ * b * y).val := by
          simp only [M, Matrix.mul_smul, Matrix.smul_mul, ← Units.val_mul, ← mul_assoc,
            mul_inv_cancel, one_mul]
        rw [mul_assoc, he, ← mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr
          ((Valuation.ne_zero_iff _).mp (by rw [hv]; exact one_ne_zero))), one_mul]
      rw [← he]
      exact (hMi.mul hbi).mul hM
    intro b hb
    apply (mem_integralSubgroup _ _ _).mpr
    refine ⟨aux b hb, ?_⟩
    rw [_root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv, ← mul_assoc]
    exact aux _ (Subgroup.inv_mem _ hb)

open BaseChange JacquetLanglands LocalField Unramified

/-- With irreducible reduction on both sides, the scalar shift and matching of
normalizing constants suffice for the weighted relative unit comparison. -/
theorem kpResidualUnitShift [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
    {m : ℕ} (χ : Fˣ →* ℂˣ) (hidx : χ.ker.index = m + 1)
    (hunit : ∀ z : Fˣ, valuation F (z : F) = 1 → χ z = 1)
    {π : 𝒪[F]} (hπ : Irreducible π) (k : ℕ) (η : F) (hη : valuation F (η - 1) < 1)
    (g u b : GeneralLinear (m + 1) F)
    (hg : g ∈ standardMaximalCompact F (m + 1)) (hu : u ∈ standardMaximalCompact F (m + 1))
    (hb : b ∈ standardMaximalCompact F (m + 1)) (hirg : Irreducible (reduce g.val).charpoly)
    (hirb : Irreducible (reduce b.val).charpoly) (he : u.val = η • (1 + (π : F) ^ k • b.val))
    (A B : ℂ) (hAB : A * ((-1 : ℂ) ^ ((m : ℤ) * k) *
      cyclicInducedSlopeScalingFactor (m + 1) 1 (residueCardinality F) (k * (m + 1))) = B) :
    RelativeUnitComparison (standardMaximalCompact F (m + 1)) g u (χ.comp determinant) A B := by
  have hr := irreducible_charpoly_of_reduce ((mem_integralSubgroup _ _ _).mp hb).1 hirb
  have hs := kpResidualUnitSupport (F := F) (d := m + 1) χ hidx hunit
  exact kpUnramifiedWeightShift F m χ hidx hunit hπ k η hη g u b hu hb
    (PerfectField.separable_of_irreducible hr) he
    (fun y => ⟨fun h => (hs b y hb hirb h).2 g hg, fun h => (hs g y hg hirg h).2 b hb⟩)
    (fun y h => (hs b y hb hirb h).1) A B hAB

end Langlands.KazhdanPatterson
