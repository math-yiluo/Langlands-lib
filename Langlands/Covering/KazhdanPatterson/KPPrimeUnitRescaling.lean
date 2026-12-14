import Langlands.Covering.KazhdanPatterson.KPResidualUnitSupport
import Langlands.Covering.KazhdanPatterson.KPResidualScalarPower
import Langlands.Covering.KazhdanPatterson.KPPrimeMatrixCentralizer

/-! # Rescaling a nonscalar principal unit commuting with a prime block -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.Matrix ValuativeRel AffineGeneric IntegralMatrixReduction GeneralLinearGroup

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {d : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) F
local notation "v" => valuation F

private theorem normalize_uniformizer [NeZero d] {π : 𝒪[F]} (hπ : Irreducible π)
    (M : Mat) (hi : IsIntegralMatrix M) (hn : M ≠ 0) :
    ∃ (k : ℕ) (a : F), M = (π : F) ^ k • (a • M) ∧ IsIntegralMatrix (a • M) ∧
      reduce (a • M) ≠ 0 := by
  obtain ⟨z, ⟨i,j,hz⟩, hN, -⟩ := kpMatrixNormalize M hn
  let w : 𝒪[F] := ⟨z, hz ▸ hi i j⟩
  have hw : w ≠ 0 := fun h => z.ne_zero (congrArg Subtype.val h)
  obtain ⟨k,t,ht⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hw hπ
  let c : F := (t.val : F)
  have hc : v c = 1 := (Valuation.Integers.isUnit_iff_valuation_eq_one
    (Valuation.integer.integers (valuation F))).mp t.isUnit
  have hw' : (z : F) = c * (π : F) ^ k := by
    change (w : F) = _
    rw [ht, Subring.coe_mul, Subring.coe_pow]
  refine ⟨k,c * (z : F)⁻¹, ?_, ?_, ?_⟩
  · rw [smul_smul, ← mul_assoc, mul_comm _ c, ← hw', mul_inv_cancel₀ z.ne_zero, one_smul]
  · rw [mul_smul]
    intro a b
    rw [Matrix.smul_apply, smul_eq_mul, map_mul, hc, one_mul]
    exact hN a b
  · intro h
    have he := congrFun (congrFun h i) j
    change resOf (((c * (z : F)⁻¹) • M) i j) = 0 at he
    rw [Matrix.smul_apply, smul_eq_mul, hz, mul_assoc, inv_mul_cancel₀ z.ne_zero, mul_one] at he
    exact ((resOf_eq_zero_iff hc.le).mp he).ne hc

/-- Rescale the first nonscalar term of a principal unit. The resulting
integral unit again has irreducible reduction. -/
def KPPrimeUnitRescaling (F : Type*) [Field F] [ValuativeRel F] (d : ℕ) : Prop :=
  d.Prime → ∀ π : 𝒪[F], Irreducible π → ∀ S U : Matrix (Fin d) (Fin d) F,
    IsIntegralMatrix S → IsIntegralMatrix U → Irreducible (reduce S).charpoly → reduce U = 1 →
    Commute S U → U ∉ (algebraMap F (Matrix (Fin d) (Fin d) F)).range →
    ∃ (k : ℕ) (η : F) (b : GeneralLinear d F), valuation F (η - 1) < 1 ∧
      b ∈ integralSubgroup (Fin d) (valuation F).integer ∧ Irreducible (reduce b.val).charpoly ∧
      U = η • (1 + (π : F) ^ k • b.val)

set_option maxHeartbeats 600000 in
theorem kpPrimeUnitRescaling : KPPrimeUnitRescaling F d := by
  intro hd π hπ S U hS hU hir hu hc hn
  let : NeZero d := ⟨hd.ne_zero⟩
  let η := U 0 0
  have hη : resOf η = 1 := by
    have h := congrFun (congrFun hu 0) 0
    exact h.trans (Matrix.one_apply_eq _)
  have hηv := val_eq_one_of_resOf_ne_zero (hU 0 0) (hη ▸ one_ne_zero)
  have hη0 : η ≠ 0 := (Valuation.ne_zero_iff _).mp (by rw [hηv]; exact one_ne_zero)
  have hη1 : v (η - 1) < 1 := by
    apply (resOf_eq_zero_iff (((valuation F).map_sub _ _).trans
      (max_le (hU 0 0) (map_one _).le))).mp
    rw [sub_eq_add_neg, resOf_add (hU 0 0) (by simp), resOf_neg (by simp), resOf_one, hη,
      add_neg_cancel]
  let M := η⁻¹ • U - 1
  have hM : IsIntegralMatrix M := by
    apply IsIntegralMatrix.sub _ isIntegralMatrix_one
    intro i j
    rw [Matrix.smul_apply, smul_eq_mul, map_mul, map_inv₀, hηv, inv_one, one_mul]
    exact hU i j
  have hUM : U = η • (1 + M) := by
    rw [show 1 + M = η⁻¹ • U from add_sub_cancel _ _, smul_smul, mul_inv_cancel₀ hη0, one_smul]
  have hne : M ≠ 0 := by
    intro h
    apply hn
    exact ⟨η, by rw [Algebra.algebraMap_eq_smul_one, hUM, h, add_zero]⟩
  obtain ⟨k,a,ha,hB,hred⟩ := normalize_uniformizer hπ M hM hne
  let B := a • M
  have hB0 : B 0 0 = 0 := by
    simp [B, M, Matrix.smul_apply, smul_eq_mul, show U 0 0 = η from rfl, inv_mul_cancel₀ hη0]
  have hcomm : S * B = B * S := by
    simp only [B, M, Matrix.mul_smul, Matrix.smul_mul, mul_sub, sub_mul, hc.eq, mul_one, one_mul]
  have hcr : Commute (reduce S) (reduce B) := by
    show reduce S * reduce B = reduce B * reduce S
    rw [← reduce_mul hS hB, ← reduce_mul hB hS, hcomm]
  have hirB := kpPrimeMatrixCentralizer hd _ _ hir hcr (by
    rintro ⟨c,h⟩
    have he := congrFun (congrFun h 0) 0
    rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one] at he
    change c = resOf (B 0 0) at he
    rw [hB0, resOf_zero] at he
    rw [he, map_zero] at h
    exact hred h.symm)
  have hdet := kpCentralizer_det_ne_zero hir hcr hred
  have hv : v B.det = 1 := valuation_det_eq_one hB hdet
  let b := Matrix.GeneralLinearGroup.mkOfDetNeZero B
    ((Valuation.ne_zero_iff _).mp (by rw [hv]; exact one_ne_zero))
  refine ⟨k,η,b,hη1, (mem_integralSubgroup _ _ _).mpr ⟨hB,?_⟩, hirB, ?_⟩
  · rw [Matrix.coe_units_inv]
    exact isIntegralMatrix_inv hB hdet
  · exact hUM.trans (by rw [ha]; rfl)

end Langlands.KazhdanPatterson
