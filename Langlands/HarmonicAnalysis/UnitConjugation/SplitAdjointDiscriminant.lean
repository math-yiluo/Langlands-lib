import Langlands.HarmonicAnalysis.UnitConjugation.RegularSet
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-! # The adjoint discriminant and eigenvalue gaps in split coordinates -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open Matrix Module Polynomial

universe u v

/-- A coordinate of a product of square matrix algebras. -/
abbrev SplitMatrixEntry {ι : Type v} (d : ι → ℕ) := Σ i, Fin (d i) × Fin (d i)

/-- The product of square matrix algebras with the specified sizes. -/
abbrev SplitMatrixProduct (F : Type u) {ι : Type v} (d : ι → ℕ) :=
  ∀ i, Matrix (Fin (d i)) (Fin (d i)) F

/-- The commutator eigenvalue on the matrix entry in the indicated factor. -/
def splitAdjointGap {F : Type u} [Sub F] {ι : Type v} {d : ι → ℕ}
    (a : ∀ i, Fin (d i) → F) (p : SplitMatrixEntry d) : F :=
  a p.1 p.2.1 - a p.1 p.2.2

variable {F : Type u} [Field F] {ι : Type v} [Fintype ι] {d : ι → ℕ}

local notation "P" => SplitMatrixProduct F d

/-- The commutator by a tuple of diagonal matrices is diagonal with the entrywise
eigenvalue differences. -/
theorem charpoly_adjoint_splitDiagonal (a : ∀ i, Fin (d i) → F) :
    (adjointEndomorphism F (fun i => diagonal (a i) : P)).charpoly =
      ∏ p : SplitMatrixEntry d, (X - C (splitAdjointGap a p)) := by
  classical
  let I := SplitMatrixEntry d
  let e : P ≃ₗ[F] (I → F) := {
    toFun := fun M p => M p.1 p.2.1 p.2.2
    invFun := fun f i j k => f ⟨i, j, k⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  let D : P := fun i => diagonal (a i)
  let L := adjointEndomorphism F D
  have hDiag : LinearMap.toMatrix' (e.conj L) = diagonal (splitAdjointGap a) := by
    ext p q
    rw [LinearMap.toMatrix'_apply, Matrix.diagonal_apply, LinearEquiv.conj_apply]
    change (D p.1 * e.symm (Pi.single q 1) p.1 - e.symm (Pi.single q 1) p.1 * D p.1) p.2.1 p.2.2 = _
    rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
    change a p.1 p.2.1 * (Pi.single q (1 : F) : I → F) p -
      (Pi.single q (1 : F) : I → F) p * a p.1 p.2.2 = _
    by_cases hpq : p = q
    · subst q
      simp [splitAdjointGap]
    · simp [hpq]
  calc
    _ = (e.conj L).charpoly := (e.charpoly_conj L).symm
    _ = (LinearMap.toMatrix' (e.conj L)).charpoly := by
      rw [← LinearMap.toMatrix_eq_toMatrix', LinearMap.charpoly_toMatrix]
    _ = _ := by rw [hDiag, Matrix.charpoly_diagonal]

open scoped Classical in
/-- At a regular split diagonal, the distinguished adjoint coefficient is the
product of the negated nonzero gaps. -/
def SplitAdjointDiscriminantStatement (F : Type u) [Field F] (ι : Type v) [Fintype ι] : Prop :=
  ∀ (d : ι → ℕ) (a : ∀ i, Fin (d i) → F),
    let D : ∀ i, Matrix (Fin (d i)) (Fin (d i)) F := fun i => diagonal (a i)
    D ∈ regularSet F _ →
    adjointEta F D = ∏ p ∈ (Finset.univ : Finset (SplitMatrixEntry d)).filter
      (fun p => splitAdjointGap a p ≠ 0), -splitAdjointGap a p

theorem splitAdjointDiscriminant : SplitAdjointDiscriminantStatement F ι := by
  classical
  intro d a D hReg
  let I := SplitMatrixEntry d
  let S : Finset I := Finset.univ.filter fun p => splitAdjointGap a p ≠ 0
  let Z : Finset I := Finset.univ.filter fun p => ¬ splitAdjointGap a p ≠ 0
  let Q : F[X] := ∏ p ∈ S, (X - C (splitAdjointGap a p))
  have hZProd : (∏ p ∈ Z, (X - C (splitAdjointGap a p))) = X ^ Z.card := by
    rw [← Finset.prod_const]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [not_not.mp (Finset.mem_filter.mp hp).2, map_zero, sub_zero]
  have hChar : (adjointEndomorphism F D).charpoly = Q * X ^ Z.card := by
    rw [charpoly_adjoint_splitDiagonal, ← hZProd]
    exact (Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun p : I => splitAdjointGap a p ≠ 0) (fun p => X - C (splitAdjointGap a p))).symm
  have hCoeff : Q.coeff 0 = ∏ p ∈ S, -splitAdjointGap a p := by
    rw [coeff_zero_eq_eval_zero, eval_prod]
    simp
  have hQ : Q.coeff 0 ≠ 0 := by
    rw [hCoeff]
    exact Finset.prod_ne_zero_iff.mpr fun p hp => neg_ne_zero.mpr (Finset.mem_filter.mp hp).2
  have hQ0 : Q ≠ 0 := fun he => hQ (by simp [he])
  have hRank : lieAlgebraRank F (∀ i, Matrix (Fin (d i)) (Fin (d i)) F) = Z.card := by
    rw [← (mem_regularSet_iff F D).mp hReg, hChar, natTrailingDegree_mul_X_pow hQ0,
      natTrailingDegree_eq_zero.mpr (Or.inr hQ), zero_add]
  change (adjointEndomorphism F D).charpoly.coeff (lieAlgebraRank F _) = _
  rw [hRank, hChar]
  simpa only [zero_add] using (coeff_mul_X_pow Q Z.card 0).trans hCoeff

/-- If the split diagonal entries are bounded by `R ≥ 1`, the adjoint
discriminant divided by `R` raised to the number of matrix entries is a lower
bound for every nonzero gap. -/
theorem splitAdjointDiscriminant_div_le_gap {K : Type u} [NormedField K] [IsUltrametricDist K]
    (a : ∀ i, Fin (d i) → K) (R : ℝ) (hR : 1 ≤ R) (ha : ∀ i j, ‖a i j‖ ≤ R)
    (hReg : (fun i => diagonal (a i)) ∈ regularSet K (∀ i, Matrix (Fin (d i)) (Fin (d i)) K))
    (p : SplitMatrixEntry d) (hp : splitAdjointGap a p ≠ 0) :
    ‖adjointEta K (fun i => diagonal (a i))‖ / R ^ Fintype.card (SplitMatrixEntry d) ≤
      ‖splitAdjointGap a p‖ := by
  classical
  let I := SplitMatrixEntry d
  let S : Finset I := Finset.univ.filter fun q => splitAdjointGap a q ≠ 0
  have hpS : p ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
  have hGap (q : I) : ‖splitAdjointGap a q‖ ≤ R := by
    rw [splitAdjointGap, sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (ha _ _) (by rw [norm_neg]; exact ha _ _))
  rw [splitAdjointDiscriminant (F := K) (ι := ι) d a hReg, norm_prod]
  simp only [norm_neg]
  rw [← Finset.mul_prod_erase S (fun q => ‖splitAdjointGap a q‖) hpS]
  apply (div_le_iff₀ (pow_pos (zero_lt_one.trans_le hR) _)).mpr
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc
    _ ≤ R ^ (S.erase p).card := by
      simpa only [Finset.prod_const] using
        (Finset.prod_le_prod₀ (s := S.erase p) (f := fun q => ‖splitAdjointGap a q‖)
          (g := fun _ => R) (fun _ _ => norm_nonneg _) (fun q _ => hGap q))
    _ ≤ _ := pow_le_pow_right₀ hR (Finset.card_le_univ (S.erase p))

end Langlands.HarmonicAnalysis.UnitConjugation
