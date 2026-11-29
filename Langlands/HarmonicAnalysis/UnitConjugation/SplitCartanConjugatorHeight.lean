import Langlands.HarmonicAnalysis.UnitConjugation.DiagonalConjugatorBound
import Mathlib.Algebra.Ring.Action.ConjAct
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-! # A conjugator height bound in terms of the split eigenvalue gaps -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open Function HarishChandraSchwartz Matrix Polynomial

universe u v

variable {F : Type u} [NormedField F]
  {ι : Type v} [Fintype ι] [DecidableEq ι] [Nonempty ι]

local notation "M" => Matrix ι ι F
local notation "G" => Mˣ

omit [Nonempty ι] in
private def matrixConjugation (g : G) : M →ₐ[F] M where
  toRingHom := ((MulSemiringAction.toRingAut (ConjAct G) M) (ConjAct.toConjAct g)).toRingHom
  commutes' c := by
    change (g : M) * algebraMap F M c * ((g⁻¹ : G) : M) = algebraMap F M c
    rw [← Algebra.commutes c (g : M), mul_assoc, Units.mul_inv, mul_one]

omit [Nonempty ι] in
private theorem aeval_conjugate_diagonal_basis (g : G) (a : ι → F) (ha : Injective a) (i : ι) :
    aeval ((g : M) * diagonal a * ((g⁻¹ : G) : M)) (Lagrange.basis Finset.univ a i) =
      (g : M) * diagonal (Pi.single i 1) * ((g⁻¹ : G) : M) := by
  change aeval (matrixConjugation g (diagonal a)) (Lagrange.basis Finset.univ a i) =
    matrixConjugation g (diagonal (Pi.single i 1))
  rw [aeval_algHom_apply]
  congr 1
  change aeval ((Matrix.diagonalAlgHom (n := ι) (α := F) F) a) (Lagrange.basis Finset.univ a i) =
    diagonal (Pi.single i 1)
  rw [aeval_algHom_apply]
  change diagonal (aeval a (Lagrange.basis Finset.univ a i)) = diagonal (Pi.single i 1)
  apply congrArg diagonal
  funext j
  rw [Polynomial.aeval_pi_apply₂, Polynomial.coe_aeval_eq_eval]
  by_cases hij : j = i
  · subst j
    rw [Pi.single_eq_same, Lagrange.eval_basis_self ha.injOn (Finset.mem_univ i)]
  · rw [Pi.single_eq_of_ne hij, Lagrange.eval_basis_of_ne (Ne.symm hij) (Finset.mem_univ j)]

variable [IsUltrametricDist F]

private theorem entryNorm_aeval_basisDivisor_le (Y : M) (x y : F) (R δ : ℝ)
    (hY : entryNorm Y ≤ R) (hy : ‖y‖ ≤ R) (hδ : 0 < δ) (hgap : δ ≤ ‖x - y‖) :
    entryNorm (aeval Y (Lagrange.basisDivisor x y)) ≤ R / δ := by
  rw [Lagrange.basisDivisor, map_mul, map_sub, aeval_X, aeval_C, aeval_C,
    ← Algebra.smul_def, Algebra.algebraMap_eq_smul_one]
  apply entryNorm_le
  intro i j
  rw [Matrix.smul_apply, smul_eq_mul, norm_mul]
  have hentry : ‖(Y - y • (1 : M)) i j‖ ≤ R := by
    rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le ((norm_le_entryNorm Y i j).trans hY) ?_)
    rw [norm_neg, norm_mul]
    have hOne : ‖(1 : M) i j‖ ≤ 1 := (norm_le_entryNorm _ i j).trans_eq entryNorm_one
    calc
      _ ≤ ‖y‖ * 1 := mul_le_mul_of_nonneg_left hOne (norm_nonneg _)
      _ ≤ R := by simpa using hy
  have hinv : ‖(x - y)⁻¹‖ ≤ δ⁻¹ := by rw [norm_inv]; exact inv_anti₀ hδ hgap
  rw [div_eq_mul_inv, mul_comm R]
  exact mul_le_mul hinv hentry (norm_nonneg _) (inv_nonneg.mpr hδ.le)

private theorem entryNorm_aeval_prod_le (Y : M) (p : ι → F[X]) (B : ℝ) (hB : 0 ≤ B)
    (S : Finset ι) (hS : ∀ j ∈ S, entryNorm (aeval Y (p j)) ≤ B) :
    entryNorm (aeval Y (∏ j ∈ S, p j)) ≤ B ^ S.card := by
  induction S using Finset.induction_on with
  | empty => simp [entryNorm_one]
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, map_mul, Finset.card_insert_of_notMem hj, pow_succ']
    exact (entryNorm_mul_le _ _).trans (mul_le_mul (hS j (Finset.mem_insert_self _ _))
      (ih fun k hk => hS k (Finset.mem_insert_of_mem hk)) (entryNorm_nonneg _) hB)

/-- A conjugate of a split diagonal matrix with bounded entries and gaps at
least `δ` has a conjugating matrix of size at most `max 1 ((R / δ) ^ (n - 1))`. -/
def SplitCartanConjugatorHeightProperty (F : Type u) [NormedField F]
    (ι : Type v) [Fintype ι] [DecidableEq ι] [Nonempty ι] : Prop :=
  ∀ (g : (Matrix ι ι F)ˣ) (a : ι → F) (R δ : ℝ), 1 ≤ R → 0 < δ →
    (∀ j, ‖a j‖ ≤ R) → (∀ i j, i ≠ j → δ ≤ ‖a i - a j‖) →
    let Y := (g : Matrix ι ι F) * diagonal a * ((g⁻¹ : (Matrix ι ι F)ˣ) : Matrix ι ι F)
    entryNorm Y ≤ R → ∃ h : (Matrix ι ι F)ˣ,
      (h : Matrix ι ι F) * diagonal a * ((h⁻¹ : (Matrix ι ι F)ˣ) : Matrix ι ι F) = Y ∧
      glNorm h ≤ max 1 ((R / δ) ^ (Fintype.card ι - 1))

/-- Over an ultrametric normed field and a nonempty finite index of size `n`, a conjugate
of a split diagonal matrix with entries of norm at most `R ≥ 1` and gaps at least `δ > 0`
has a conjugating matrix of size at most `max 1 ((R / δ) ^ (n - 1))`. -/
def SplitCartanConjugatorHeightStatement (F : Type u) [NormedField F] [IsUltrametricDist F]
    (ι : Type v) [Fintype ι] [DecidableEq ι] [Nonempty ι] : Prop :=
  ∀ (g : (Matrix ι ι F)ˣ) (a : ι → F) (R δ : ℝ), 1 ≤ R → 0 < δ →
    (∀ j, ‖a j‖ ≤ R) → (∀ i j, i ≠ j → δ ≤ ‖a i - a j‖) →
    let Y := (g : Matrix ι ι F) * diagonal a * ((g⁻¹ : (Matrix ι ι F)ˣ) : Matrix ι ι F)
    entryNorm Y ≤ R → ∃ h : (Matrix ι ι F)ˣ,
      (h : Matrix ι ι F) * diagonal a * ((h⁻¹ : (Matrix ι ι F)ˣ) : Matrix ι ι F) = Y ∧
      glNorm h ≤ max 1 ((R / δ) ^ (Fintype.card ι - 1))

theorem splitCartanConjugatorHeight : SplitCartanConjugatorHeightStatement F ι := by
  classical
  intro g a R δ hR hδ ha hgap Y hY
  have hinj : Injective a := by
    intro i j hij
    by_contra hn
    have h := hgap i j hn
    rw [hij, sub_self, norm_zero] at h
    exact hδ.not_ge h
  obtain ⟨h, heq, _, hbound⟩ := diagonalConjugatorBound (F := F) (ι := ι) g a
    (max 1 ((R / δ) ^ (Fintype.card ι - 1))) (le_max_left _ _) (fun i => by
      rw [← aeval_conjugate_diagonal_basis g a hinj i, Lagrange.basis]
      have hB : 0 ≤ R / δ := div_nonneg (zero_le_one.trans hR) hδ.le
      have h := entryNorm_aeval_prod_le Y (fun j => Lagrange.basisDivisor (a i) (a j)) _ hB
        (Finset.univ.erase i) (fun j hj => entryNorm_aeval_basisDivisor_le _ _ _ _ _ hY
          (ha j) hδ (hgap i j (Finset.mem_erase.mp hj).1.symm))
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ] at h
      exact h.trans (le_max_right _ _))
  exact ⟨h, heq, hbound⟩

end Langlands.HarmonicAnalysis.UnitConjugation
