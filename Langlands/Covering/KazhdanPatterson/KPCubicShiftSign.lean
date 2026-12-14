import Langlands.Covering.KazhdanPatterson.KPUnitHeckeOdd
import Langlands.Covering.KazhdanPatterson.KPTraceUnitRootSums

/-! # The cubic sign from irreducible reduction -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.Matrix ValuativeRel AffineGeneric IntegralMatrixReduction JacquetLanglands
open GeneralLinearGroup (integralSubgroup mem_integralSubgroup)
open CharZeroLocalField

set_option maxHeartbeats 600000 in
/-- The product of the pairwise sums in dimension three is the characteristic
polynomial evaluated at the trace. -/
theorem kpRootSumDiscriminant_fin_three {F : Type*} [Field F] (M : Matrix (Fin 3) (Fin 3) F) :
    kpRootSumDiscriminant M = (Matrix.scalar (Fin 3) M.trace - M).det := by
  let f : Fin 3 → KPIndexPair 3 := ![⟨(0,1), by decide⟩, ⟨(0,2), by decide⟩, ⟨(1,2), by decide⟩]
  have hf : Function.Bijective f := by
    change (∀ i j, f i = f j → i = j) ∧ (∀ p, ∃ i, f i = p)
    unfold f
    decide
  let e := Equiv.ofBijective f hf
  rw [kpRootSumDiscriminant, ← Matrix.det_reindex_self e.symm, Matrix.det_fin_three,
    Matrix.det_fin_three, Matrix.trace_fin_three]
  simp [Matrix.reindex_apply, e, f, kpSkewDerivationMatrix, Matrix.scalar_apply]
  ring

variable {F : Type} [Field F] [ValuativeRel F] {n : ℕ}

theorem kpRootSumDiscriminant_unit_fin_three {M : Matrix (Fin 3) (Fin 3) F}
    (hi : IsIntegralMatrix M) (hir : Irreducible (reduce M).charpoly) :
    valuation F (kpRootSumDiscriminant M) = 1 := by
  rw [kpRootSumDiscriminant_fin_three]
  have hs : IsIntegralMatrix (Matrix.scalar (Fin 3) M.trace) := by
    intro i j
    by_cases h : i = j <;> simp [Matrix.scalar_apply, h, hi.trace]
  apply valuation_det_eq_one (hs.sub hi)
  have he : reduce (Matrix.scalar (Fin 3) M.trace - M) =
      Matrix.scalar (Fin 3) (resOf M.trace) - reduce M := by
    ext i j
    rw [sub_eq_add_neg, reduce, Matrix.map_apply, Matrix.add_apply, resOf_add (hs i j) (hi.neg i j),
      Matrix.neg_apply, resOf_neg (hi i j)]
    by_cases h : i = j <;> simp [reduce, Matrix.scalar_apply, h, sub_eq_add_neg]
  rw [he, ← Matrix.eval_charpoly]
  exact hir.not_isRoot_of_natDegree_ne_one (by simp [Matrix.charpoly_natDegree_eq_dim])

variable [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]

/-- Irreducible cubic reduction suffices for triviality of the sign. -/
def KPCubicShiftSign (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (n : ℕ) : Prop :=
  valuation F (2 : F) = 1 → ∀ g ∈ integralSubgroup (Fin 3) 𝒪[F],
    IsRegularSemisimple (g ^ n) → Irreducible (reduce g.val).charpoly → kpStarSign g = 1

theorem kpCubicShiftSign : KPCubicShiftSign F n := by
  intro h₂ g hg hr hir
  obtain ⟨hi, hj⟩ := (mem_integralSubgroup _ _ _).mp hg
  exact kpStarSign_eq_one_of_unit_rootSum g hr h₂ hi hj (kpRootSumDiscriminant_unit_fin_three hi hir)

theorem kpSmallPrimeShiftSign_three (h₂ : valuation F (2 : F) = 1) :
    KPSmallPrimeShiftSign F 3 n := by
  intro g s u x hj hs hu hr _ _ hir π a η b _ _ _ _ _
  have hg := hj.1.symm ▸ Subgroup.mul_mem _ hs hu
  rw [kpCubicShiftSign h₂ g hg hr hir, pow_mul, show 3 - 1 = 2 from rfl, Int.units_sq, one_pow]

end Langlands.KazhdanPatterson
