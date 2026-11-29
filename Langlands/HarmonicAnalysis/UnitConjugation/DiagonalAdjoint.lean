import Langlands.HarmonicAnalysis.UnitConjugation.IdempotentCentralizer
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Eigenspace.Zero

/-! # Regular diagonal adjoint actions and centralizers in matrix algebras -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open Function Matrix Module Polynomial Set

universe u v

/-- For a diagonal matrix with distinct entries, the zero multiplicity of the
commutator is the matrix size, its image complements the centralizer, and the
centralizer consists of polynomials in the matrix. -/
def DiagonalAdjointStatement : Prop :=
  ∀ (F : Type u) [Field F] (ι : Type v) [Fintype ι] [DecidableEq ι]
    (a : ι → F), Injective a →
    let D := diagonal a
    let C := Subalgebra.centralizer F ({D} : Set (Matrix ι ι F))
    (adjointEndomorphism F D).charpoly.natTrailingDegree = Fintype.card ι ∧
      IsCompl (LinearMap.range (adjointEndomorphism F D)) C.toSubmodule ∧
      ∀ M ∈ C, ∃ p : F[X], aeval D p = M

theorem diagonalAdjoint : DiagonalAdjointStatement.{u, v} := by
  intro F _ ι _ _ a ha
  let D := diagonal a
  let C := Subalgebra.centralizer F ({D} : Set (Matrix ι ι F))
  let L : End F (Matrix ι ι F) := adjointEndomorphism F D
  have hL (M : Matrix ι ι F) (i j : ι) : L M i j = (a i - a j) * M i j := by
    change (adjointEndomorphism F (diagonal a) M) i j = _
    rw [adjointEndomorphism_apply, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
    ring
  have hPow (k : ℕ) (M : Matrix ι ι F) (i j : ι) :
      ((L ^ k) M) i j = (a i - a j) ^ k * M i j := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', Module.End.mul_apply, hL, ih, pow_succ', mul_assoc]
  have hdiag (M : Matrix ι ι F) (hM : M ∈ L.maxGenEigenspace 0) : diagonal (diag M) = M := by
    obtain ⟨k, hk⟩ := (L.mem_maxGenEigenspace 0 M).mp hM
    rw [zero_smul, sub_zero] at hk
    ext i j
    by_cases hij : i = j
    · subst j
      exact diagonal_apply_eq _ _
    · rw [diagonal_apply_ne _ hij]
      have hzero := congrArg (fun N : Matrix ι ι F => N i j) hk
      change ((L ^ k) M) i j = 0 at hzero
      rw [hPow] at hzero
      exact ((mul_eq_zero.mp hzero).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr (ha.ne hij)))).symm
  have hdiagC (v : ι → F) : diagonal v ∈ C := by
    apply (IdempotentCentralizer.mem_centralizer_singleton_iff F).mpr
    exact (Matrix.commute_diagonal a v).eq
  have hdiagGen (v : ι → F) : diagonal v ∈ L.maxGenEigenspace 0 := by
    rw [Module.End.mem_maxGenEigenspace]
    refine ⟨1, ?_⟩
    rw [zero_smul, sub_zero, pow_one]
    ext i j
    rw [hL]
    by_cases hij : i = j
    · subst j
      simp
    · simp [diagonal_apply_ne _ hij]
  have hGC (M : Matrix ι ι F) (hM : M ∈ C) : M ∈ L.maxGenEigenspace 0 := by
    rw [Module.End.mem_maxGenEigenspace, zero_smul, sub_zero]
    refine ⟨1, ?_⟩
    rw [pow_one, show L M = D * M - M * D from adjointEndomorphism_apply F D M]
    exact sub_eq_zero.mpr ((IdempotentCentralizer.mem_centralizer_singleton_iff F).mp hM)
  have hGen : L.maxGenEigenspace 0 = LinearMap.range (Matrix.diagonalLinearMap ι F F) := by
    ext M
    constructor
    · intro hM
      exact ⟨diag M, hdiag M hM⟩
    · rintro ⟨v, rfl⟩
      exact hdiagGen v
  have hDegree : L.charpoly.natTrailingDegree = Fintype.card ι := by
    rw [← LinearMap.finrank_maxGenEigenspace_zero_eq, hGen,
      LinearMap.finrank_range_of_inj Matrix.diagonal_injective, Module.finrank_pi]
  have hDisj : Disjoint (LinearMap.range L) C.toSubmodule := by
    rw [Submodule.disjoint_def]
    intro M hRM hCM
    have hEq := hdiag M (hGC M hCM)
    obtain ⟨N, hN⟩ := hRM
    have hdiag0 : diag M = 0 := by
      funext i
      change M i i = 0
      rw [← hN, hL, sub_self, zero_mul]
    rw [← hEq, hdiag0]
    exact diagonal_zero
  have hSup : LinearMap.range L ⊔ C.toSubmodule = ⊤ := by
    apply top_unique
    intro M _
    let N : Matrix ι ι F := fun i j => M i j / (a i - a j)
    refine Submodule.mem_sup.mpr ⟨L N, ⟨N, rfl⟩, diagonal (diag M), hdiagC _, ?_⟩
    ext i j
    rw [Matrix.add_apply, hL]
    by_cases hij : i = j
    · subst j
      simp
    · rw [diagonal_apply_ne _ hij, add_zero]
      change (a i - a j) * (M i j / (a i - a j)) = M i j
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ (sub_ne_zero.mpr (ha.ne hij))]
  have hInterpolate (M : Matrix ι ι F) (hM : M ∈ C) : ∃ p : F[X], aeval D p = M := by
    let p := Lagrange.interpolate Finset.univ a (diag M)
    refine ⟨p, ?_⟩
    change aeval ((Matrix.diagonalAlgHom (n := ι) (α := F) F) a) p = M
    rw [Polynomial.aeval_algHom_apply]
    change diagonal (aeval a p) = M
    rw [← hdiag M (hGC M hM)]
    congr 1
    funext i
    rw [Polynomial.aeval_pi_apply₂, Polynomial.coe_aeval_eq_eval]
    exact Lagrange.eval_interpolate_at_node (diag M) ha.injOn (Finset.mem_univ i)
  exact ⟨hDegree, ⟨hDisj, codisjoint_iff.mpr hSup⟩, hInterpolate⟩

end Langlands.HarmonicAnalysis.UnitConjugation
