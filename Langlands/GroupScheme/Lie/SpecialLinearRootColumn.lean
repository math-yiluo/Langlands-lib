import Langlands.GroupScheme.Reductive.SpecialLinearRoots
import Langlands.GroupScheme.Lie.PrimePowerFieldExtension
import Langlands.GroupScheme.Lie.AffineBracketMatrix
import Langlands.GroupScheme.Lie.FieldAlgebraLie
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # Single-column subspaces of the special linear Lie algebra -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Matrix Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.GroupScheme.SpecialLinear.FinSucc

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

variable {k : Type u} [Field k] {n : ℕ}

local notation "Base" => CommRingCat.of k
local notation "SL" => groupScheme (Fin (n + 1)) Base
local notation "L" => Additive (lieKernel SL k)

/-- A matrix supported at a single off-diagonal position gives a vector in
the corresponding weight space of the diagonal torus. -/
theorem mem_weightSpace_of_lieMatrix_single {i j : Fin (n + 1)} {c : k} {x : L}
    (hx : lieMatrix x = Matrix.single i j c) :
    x ∈ weightSpace (diagonalTorus n Base) (rootChar n k i j) := by
  rw [mem_weightSpace_diagonalTorus_iff_support, hx, characterCoordEquiv_rootChar]
  intro r s hrs
  obtain ⟨rfl, rfl⟩ : i = r ∧ j = s := by
    by_contra h
    exact hrs (Matrix.single_apply_of_ne _ _ _ _ _ h)
  rfl

/-- Conjugating an off-diagonal matrix unit by a determinant-one change of
one column gives any nonzero matrix supported in the target column with
zero diagonal entry. -/
private theorem exists_single_conjugate_column (j : Fin (n + 1))
    (v : Fin (n + 1) → k) (hvj : v j = 0) (hv : v ≠ 0) :
    ∃ (i : Fin (n + 1)) (_ : i ≠ j) (g : Matrix.SpecialLinearGroup (Fin (n + 1)) k),
      g.val * Matrix.single i j (v i) * (g⁻¹).val = Matrix.vecMulVec v (Pi.single j 1) := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  have hij : i ≠ j := fun h => hi (h ▸ hvj)
  let u := fun s => (v i)⁻¹ * v s
  let M := (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) k).updateCol i u
  have hu (s : Fin (n + 1)) : (v i) * u s = v s := by
    rw [show u s = (v i)⁻¹ * v s from rfl, ← mul_assoc, mul_inv_cancel₀ hi, one_mul]
  have hui : u i = 1 := inv_mul_cancel₀ hi
  have huj : u j = 0 := by simp [u, hvj]
  have hvSum : (fun r => ∑ s, u s • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) k) r s) = u := by
    funext r
    simp [Matrix.one_apply, smul_eq_mul]
  have hdet : M.det = 1 := by
    have h := Matrix.det_updateCol_sum (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) k) i u
    rw [hvSum] at h
    simpa only [Matrix.det_one, smul_eq_mul, mul_one, hui, M] using h
  let g : Matrix.SpecialLinearGroup (Fin (n + 1)) k := ⟨M, hdet⟩
  refine ⟨i, hij, g, ?_⟩
  let N := Matrix.vecMulVec v (Pi.single j 1)
  have hsingle : Matrix.single i j (v i) = Matrix.vecMulVec (Pi.single i (v i)) (Pi.single j 1) := by
    ext r s
    simp only [Matrix.single_apply, Matrix.vecMulVec_apply, Pi.single_apply]
    by_cases hr : i = r
    · subst r
      by_cases hs : j = s
      · subst s
        simp
      · simp [hs, Ne.symm hs]
    · simp [hr, Ne.symm hr]
  have hMleft : M *ᵥ Pi.single i (v i) = v := by
    rw [Matrix.mulVec_single]
    ext r
    simpa only [Matrix.col_apply, M, Matrix.updateCol_self, Pi.smul_apply,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, mul_comm] using hu r
  have hMright : Pi.single j 1 ᵥ* M = Pi.single j 1 := by
    rw [Matrix.single_one_vecMul]
    ext r
    by_cases hr : r = i
    · subst r
      simp [M, huj, hij]
    · simp [M, Matrix.updateCol_ne hr, Matrix.one_apply, Pi.single_apply, eq_comm]
  have hmove : g.val * Matrix.single i j (v i) = N * g.val := by
    change M * Matrix.single i j (v i) = Matrix.vecMulVec v (Pi.single j 1) * M
    rw [hsingle, Matrix.mul_vecMulVec, hMleft, Matrix.vecMulVec_mul, hMright]
  change g.val * Matrix.single i j (v i) * (g⁻¹).val = N
  rw [hmove, Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
    Matrix.SpecialLinearGroup.coe_one, mul_one]

/-- The tangent matrix of the actual adjoint action of an affine `SL` point
is the conjugation by its determinant-one matrix. -/
theorem lieMatrix_adjoint (g : Lie.AffinePoints SL k) (x : L) :
    lieMatrix (adjoint SL k g x) =
      (affinePointsEquiv (Fin (n + 1)) Base (CommAlgCat.of Base k) g).val * lieMatrix x *
        ((affinePointsEquiv (Fin (n + 1)) Base (CommAlgCat.of Base k) g)⁻¹).val := by
  let ρ : MatrixRepresentation SL (Fin (n + 1)) := inclusion (Fin (n + 1)) Base
  have h := ρ.tangentMatrix_conjugation k g x.toMul
  rw [MatrixRepresentation.affineMatrix_apply, affinePointsEquiv_inclusion] at h
  exact h

/-- A nonzero Lie vector whose matrix has a single column with zero diagonal
entry is an actual adjoint conjugate of a diagonal root vector. -/
theorem exists_adjoint_rootVector_of_lieMatrix_column (j : Fin (n + 1))
    (v : Fin (n + 1) → k) (hvj : v j = 0) (hv : v ≠ 0) {x : L}
    (hx : lieMatrix x = Matrix.vecMulVec v (Pi.single j 1)) :
    ∃ (i : Fin (n + 1)) (g : Lie.AffinePoints SL k) (y : L),
      i ≠ j ∧ y ∈ weightSpace (diagonalTorus n Base) (rootChar n k i j) ∧
        adjoint SL k g y = x := by
  obtain ⟨i, hij, g, hg⟩ := exists_single_conjugate_column j v hvj hv
  obtain ⟨y, hy⟩ := exists_lieMatrix_eq (R := Base) _ (Matrix.trace_single_eq_of_ne i j (v i) hij)
  let e := affinePointsEquiv (Fin (n + 1)) Base (CommAlgCat.of Base k)
  refine ⟨i, e.symm g, y, hij, mem_weightSpace_of_lieMatrix_single hy,
    lieMatrix_injective (R := Base) (A := k) ?_⟩
  rw [lieMatrix_adjoint, e.apply_symm_apply, hy, hx]
  exact hg

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The Lie matrix of a bracket is the matrix commutator. -/
theorem lieMatrix_lie (x y : L) : lieMatrix ⁅x, y⁆ = lieMatrix x * lieMatrix y -
    lieMatrix y * lieMatrix x := by
  let m := GeneralLinear.DualNumber.pointKernelLieEquiv.symm.toLieHom.comp
    (Lie.targetMapLieHom (inclusion (Fin (n + 1)) Base) k)
  change m ⁅x, y⁆ = m x * m y - m y * m x
  rw [LieHom.map_lie, Ring.lie_def]

/-- The single-column subspace with zero diagonal is covered by the conjugates
of diagonal root lines on its nonzero vectors. -/
def SpecialLinearRootColumnStatement : Prop :=
  ∀ (k : Type u) [Field k] (n : ℕ) (j : Fin (n + 1)) (v : Fin (n + 1) → k),
    let Rk := CommRingCat.of k
    let S := groupScheme (Fin (n + 1)) Rk
    let V := Additive (lieKernel S k)
    v j = 0 → v ≠ 0 → ∀ (x : V), lieMatrix x = Matrix.vecMulVec v (Pi.single j 1) →
      ∃ (i : Fin (n + 1)) (g : Lie.AffinePoints S k) (y : V),
        i ≠ j ∧ y ∈ weightSpace (diagonalTorus n Rk) (rootChar n k i j) ∧ adjoint S k g y = x

theorem specialLinearRootColumn : SpecialLinearRootColumnStatement.{u} := by
  intro k _ n j v
  dsimp only
  intro hvj hv x hx
  exact exists_adjoint_rootVector_of_lieMatrix_column j v hvj hv hx

end Langlands.GroupScheme.SpecialLinear.FinSucc
