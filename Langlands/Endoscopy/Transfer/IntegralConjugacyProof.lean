import Langlands.Endoscopy.Transfer.IntegralConjugacy
import Langlands.LinearAlgebra.DivisionMatrixIntegerConjugation
import Langlands.BaseChange.WeylDiscriminantTopology

/-! # Integral conjugacy via a monic annihilator -/

noncomputable section
open ValuativeRel Polynomial
namespace Langlands.Endoscopy.Transfer.Exponential
open IntegralMatrixReduction
universe u

namespace IntegralConjugacy
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}

private theorem clopen (n : ℕ) : IsClopen {A : Matrix (Fin n) (Fin n) F |
    ∀ i : ℕ, valuation F (A.charpoly.coeff i) ≤ 1} := by
  let s := fun i : Fin (n + 1) => {A : Matrix (Fin n) (Fin n) F |
    valuation F (A.charpoly.coeff i.val) ≤ 1}
  suffices h : {A : Matrix (Fin n) (Fin n) F | ∀ i : ℕ, valuation F (A.charpoly.coeff i) ≤ 1} =
      ⋂ i, s i by
    rw [h]
    apply isClopen_iInter_of_finite
    intro i
    exact (Valuation.isClopen_integer (v := valuation F)).preimage
      (BaseChange.continuous_matrix_charpoly_coeff i.val)
  ext A
  rw [Set.mem_iInter]
  refine ⟨fun h i => h i.val, fun h i => ?_⟩
  by_cases hi : i < n + 1
  · exact h ⟨i, hi⟩
  · have ht : A.charpoly.natDegree < i := by
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
      omega
    rw [coeff_eq_zero_of_natDegree_lt ht, map_zero]
    exact zero_le_one

end IntegralConjugacy

theorem integralConjugacy : IntegralConjugacyStatement.{u} := by
  intro F _ _ _ _ n
  refine ⟨IntegralConjugacy.clopen n, fun A => ⟨?_, ?_⟩⟩
  · intro hA
    exact LinearAlgebra.DivisionMatrixIntegerConjugation.exists_units_conj_integral_of_aeval
      (v := valuation F) A A.charpoly A.charpoly_monic hA A.aeval_self_charpoly
  rintro ⟨u, hu⟩ i
  have h : (u.val * A * (u⁻¹).val).charpoly = A.charpoly := by simp
  rw [← h, charpoly_eq_map hu, coeff_map]
  exact ((toInteger _ hu).charpoly.coeff i).property

end Langlands.Endoscopy.Transfer.Exponential
