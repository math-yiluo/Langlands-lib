import Langlands.BaseChange.OrdinaryWeylDifferential
import Langlands.BaseChange.WeylDiscriminantEigenvalues
import Langlands.Representation.Whittaker.Iwasawa
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.StdBasis

/-! # The split Weyl discriminant of a general linear group -/

noncomputable section

namespace Langlands.BaseChange

open Matrix _root_.Polynomial JacquetLanglands
open Langlands.GeneralLinear.Iwasawa (diagonalUnits diagonalUnits_val)

universe u v

variable {F : Type u} [Field F] {n : ℕ}

/-- The matrix of the adjoint defect in the matrix units. -/
def adjointDefectMatrix (g : GeneralLinear n F) : Matrix (Fin n × Fin n) (Fin n × Fin n) F :=
  LinearMap.toMatrix (Matrix.stdBasis F (Fin n) (Fin n)) (Matrix.stdBasis F (Fin n) (Fin n))
    (adjointDefect g)

@[simp]
theorem adjointDefectMatrix_apply (g : GeneralLinear n F) (p q : Fin n × Fin n) :
    adjointDefectMatrix g p q = g p.1 q.1 * g⁻¹ q.2 p.2 - (1 : Matrix _ _ F) p q := by
  have hrepr (a : Matrix (Fin n) (Fin n) F) :
      (Matrix.stdBasis F (Fin n) (Fin n)).repr a p = a p.1 p.2 := by
    obtain ⟨i, j⟩ := p
    simp [Matrix.stdBasis, Pi.basis_repr]
  rw [adjointDefectMatrix, LinearMap.toMatrix_apply, hrepr, Matrix.stdBasis_eq_single,
    adjointDefect_apply, Matrix.sub_apply, mul_assoc]
  have hmul : (g.val * (Matrix.single q.1 q.2 1 * g⁻¹.val) :
      Matrix (Fin n) (Fin n) F) p.1 p.2 =
      g p.1 q.1 * g⁻¹ q.2 p.2 := by
    simp [Matrix.mul_apply, Matrix.single_apply, ite_and]
  rw [hmul]
  simp only [Matrix.single_apply, Matrix.one_apply, Prod.ext_iff, eq_comm (a := p.1),
    eq_comm (a := p.2)]

private theorem adjointDefectMatrix_charpoly (g : GeneralLinear n F) :
    (adjointDefectMatrix g).charpoly = (adjointDefect g).charpoly :=
  LinearMap.charpoly_toMatrix (adjointDefect g) (Matrix.stdBasis F (Fin n) (Fin n))

/-- Extension of scalars maps the Weyl discriminant to the Weyl discriminant. -/
theorem weylDiscriminant_baseChange (E : Type v) [Field E] [Algebra F E]
    (g : GeneralLinear n F) :
    weylDiscriminant (baseChange F E n g) = algebraMap F E (weylDiscriminant g) := by
  have hmap : adjointDefectMatrix (baseChange F E n g) =
      (adjointDefectMatrix g).map (algebraMap F E) := by
    ext p q
    simp only [adjointDefectMatrix_apply, Matrix.map_apply, ← map_inv (baseChange F E n),
      baseChange_apply_apply, map_sub, map_mul]
    congr 1
    by_cases h : p = q <;> simp [Matrix.one_apply, h]
  change (adjointDefect (baseChange F E n g)).charpoly.coeff n =
    algebraMap F E ((adjointDefect g).charpoly.coeff n)
  simp only [← adjointDefectMatrix_charpoly, hmap, Matrix.charpoly_map, coeff_map]

private def eigenvalueRatioDefect (a : Fin n → Fˣ) (p : Fin n × Fin n) : F :=
  (a p.1 : F) / (a p.2 : F) - 1

variable {K : Type u} [NormedField K]

/-- If the diagonal entries have equal norms, one orientation of every pair
of distinct eigenlines gives the square root of the discriminant norm. -/
def GeneralLinearSplitWeylDiscriminantStatement : Prop :=
  ∀ (K : Type u) [NormedField K] (n : ℕ) (a : Fin n → Kˣ),
    (∀ i j, ‖(a i : K)‖ = ‖(a j : K)‖) →
    ∀ w : Equiv.Perm (Fin n),
      Real.sqrt ‖weylDiscriminant (diagonalUnits a)‖ =
        ∏ p : Fin n × Fin n with p.2 < p.1,
          ‖(a (w.symm p.1) : K) / (a (w.symm p.2) : K) - 1‖

theorem generalLinearSplitWeylDiscriminant : GeneralLinearSplitWeylDiscriminantStatement.{u} := by
  intro K _ n a ha w
  let S : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 ≠ p.2
  let L : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.2 < p.1
  let U : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 < p.2
  let f (p : Fin n × Fin n) := ‖eigenvalueRatioDefect a p‖
  let f' (p : Fin n × Fin n) := f (w.symm p.1, w.symm p.2)
  have hsymm (p : Fin n × Fin n) : f p.swap = f p := by
    change ‖(a p.2 : K) / (a p.1 : K) - 1‖ = ‖(a p.1 : K) / (a p.2 : K) - 1‖
    rw [div_sub_one (Units.ne_zero (a p.1)), div_sub_one (Units.ne_zero (a p.2)),
      norm_div, norm_div, ha p.1 p.2, norm_sub_rev]
  have hreindex : (∏ p ∈ S, f p) = ∏ p ∈ S, f' p := by
    refine Finset.prod_equiv (Equiv.prodCongr w w) ?_ ?_
    · intro p
      simp [S, w.injective.eq_iff]
    · intro p _
      simp [f']
  have hpart : S = L ∪ U := by
    ext p
    simp only [S, L, U, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ne_iff_lt_or_gt.trans or_comm
  have hdisj : Disjoint L U := by
    refine Finset.disjoint_left.mpr fun p hp hq => ?_
    exact (by simpa [L] using hp : p.2 < p.1).asymm (by simpa [U] using hq)
  have hswap : (∏ p ∈ U, f' p) = ∏ p ∈ L, f' p := by
    refine Finset.prod_equiv (Equiv.prodComm (Fin n) (Fin n)) ?_ ?_
    · intro p
      simp [U, L]
    · intro p _
      exact (hsymm (w.symm p.1, w.symm p.2)).symm
  have hnorm : ‖weylDiscriminant (diagonalUnits a)‖ = ∏ p ∈ S, f p := by
    rw [weylDiscriminant_diagonalUnits, norm_prod]
    refine Finset.prod_congr ?_ fun p _ => norm_sub_rev _ _
    ext p
    simp [S, Finset.mem_offDiag]
  change Real.sqrt ‖weylDiscriminant (diagonalUnits a)‖ = ∏ p ∈ L, f' p
  rw [hnorm, hreindex, hpart, Finset.prod_union hdisj, hswap, ← pow_two,
    Real.sqrt_sq (Finset.prod_nonneg fun _ _ => norm_nonneg _)]

end Langlands.BaseChange
