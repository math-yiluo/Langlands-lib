import Langlands.BaseChange.Norm
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.LinearAlgebra.Semisimple

/-! # Semisimplicity under matrix conjugation and change of field -/

noncomputable section

namespace Langlands.BaseChange

open JacquetLanglands Matrix Module _root_.Polynomial

variable {F : Type*} [Field F] {n : ℕ}

local notation "Mat" => Matrix (Fin n) (Fin n)

/-- A square matrix is semisimple when its action on column vectors is semisimple. -/
def IsSemisimpleMatrix (M : Mat F) : Prop :=
  Module.End.IsSemisimple M.toLin'

/-- A squarefree annihilating polynomial for the matrix also annihilates its column action. -/
private theorem isSemisimple_toLin'_of_aeval_eq_zero (M : Mat F) {p : F[X]}
    (hp : Squarefree p) (hM : aeval M p = 0) : Module.End.IsSemisimple M.toLin' := by
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero hp
  change aeval (Matrix.toLinAlgEquiv' M) p = 0
  rw [aeval_algHom_apply, hM, map_zero]

/-- A diagonal matrix is semisimple, including when some of its entries coincide. -/
theorem isSemisimple_toLin'_diagonal (d : Fin n → F) :
    IsSemisimpleMatrix (diagonal d) := by
  classical
  let S := Finset.univ.image d
  let p : F[X] := ∏ z ∈ S, (X - C z)
  have hp : p.Separable := separable_prod_X_sub_C_iff'.mpr (fun _ _ _ _ h => h)
  have h (i : Fin n) : aeval (d i) p = 0 := by
    change aeval (d i) (∏ z ∈ S, (X - C z)) = 0
    rw [map_prod]
    apply Finset.prod_eq_zero (Finset.mem_image_of_mem d (Finset.mem_univ i))
    simp
  refine isSemisimple_toLin'_of_aeval_eq_zero _ hp.squarefree ?_
  change aeval (diagonalAlgHom F d) p = 0
  rw [aeval_algHom_apply, aeval_pi]
  change diagonal (fun i => aeval (d i) p) = 0
  simp only [h, diagonal_zero]

/-- Changing the column basis preserves semisimplicity. -/
theorem isSemisimple_toLin'_conj_iff (g : GeneralLinear n F) (M : Mat F) :
    IsSemisimpleMatrix (((g⁻¹ : GeneralLinear n F).val * M) * g.val) ↔
      IsSemisimpleMatrix M := by
  let e := Matrix.toLin'OfInv g.val_inv g.inv_val
  refine (LinearEquiv.isSemisimple_iff M.toLin' _ e ?_).symm
  change (g⁻¹ : GeneralLinear n F).val.toLin' ∘ₗ M.toLin' =
    ((g⁻¹ : GeneralLinear n F).val * M * g.val).toLin' ∘ₗ (g⁻¹ : GeneralLinear n F).val.toLin'
  rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, mul_assoc ((g⁻¹ : GeneralLinear n F).val * M),
    Units.mul_inv, mul_one]

/-- Over a perfect field semisimplicity is preserved and reflected by extending matrix
coefficients along a field embedding. -/
theorem isSemisimple_toLin'_map_iff [PerfectField F] {L : Type*} [Field L]
    (f : F →+* L) (M : Mat F) :
    IsSemisimpleMatrix (M.map f) ↔ IsSemisimpleMatrix M := by
  let : Algebra F L := f.toAlgebra
  let φ : Mat F →ₐ[F] Mat L := (Algebra.ofId F L).mapMatrix
  have hφ : Function.Injective φ := fun _ _ h =>
    Matrix.ext fun i j => f.injective (congrArg (fun A : Mat L => A i j) h)
  have heval (p : F[X]) : aeval (M.map f) (p.map f) = φ (aeval M p) := by
    change aeval (φ M) (p.map (algebraMap F L)) = _
    rw [aeval_map_algebraMap, aeval_algHom_apply]
  constructor
  · intro hs
    change Module.End.IsSemisimple (M.map f).toLin' at hs
    have hs' := hs.minpoly_squarefree
    rw [Matrix.minpoly_toLin'] at hs'
    have hrad : IsRadical (minpoly F M) := by
      intro k p hp
      rw [minpoly.dvd_iff] at hp ⊢
      apply hφ
      rw [map_zero, ← heval p, ← minpoly.dvd_iff]
      apply hs'.isRadical k
      rw [minpoly.dvd_iff, ← Polynomial.map_pow, heval, hp, map_zero]
    exact isSemisimple_toLin'_of_aeval_eq_zero M
      (hrad.squarefree (minpoly.ne_zero (Matrix.isIntegral M))) (minpoly.aeval F M)
  · intro hs
    change Module.End.IsSemisimple M.toLin' at hs
    have hs' := hs.minpoly_squarefree
    rw [Matrix.minpoly_toLin'] at hs'
    have hsep := PerfectField.separable_iff_squarefree.mpr hs'
    apply isSemisimple_toLin'_of_aeval_eq_zero _ (hsep.map (f := f)).squarefree
    rw [heval, minpoly.aeval, map_zero]

end Langlands.BaseChange
