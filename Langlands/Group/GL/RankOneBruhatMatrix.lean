import Langlands.Group.GL.Transvection
import Mathlib.LinearAlgebra.Matrix.Transvection

/-! # The rank-one Bruhat identity for elementary matrices -/

namespace Langlands.GeneralLinear

variable {F : Type*} [Field F] {r : ℕ}

/-- The matrix `1 + (a - 1) E_{ii} + (b - 1) E_{jj}`. For distinct `i` and `j` it is the
diagonal matrix with `a` at `i`, `b` at `j` and `1` elsewhere; for `i = j` its entry at `i`
is `a + b - 1`. -/
def twoPointDiagonal (i j : Fin r) (a b : F) : Matrix (Fin r) (Fin r) F :=
  1 + Matrix.single i i (a - 1) + Matrix.single j j (b - 1)

/-- `ū(c) u(b) = u(b/d) diag(1/d, d) ū(c/d)` with `d = 1 + c b`, at the coordinates `i ≠ j`. -/
theorem transvection_lower_mul_upper {i j : Fin r} (hij : i ≠ j) (b c : F)
    (hd : 1 + c * b ≠ 0) :
    Matrix.transvection j i c * Matrix.transvection i j b =
      Matrix.transvection i j (b / (1 + c * b)) *
        twoPointDiagonal i j (1 + c * b)⁻¹ (1 + c * b) *
          Matrix.transvection j i (c / (1 + c * b)) := by
  have hji : j ≠ i := hij.symm
  have hd' : 1 + b * c ≠ 0 := by rwa [mul_comm]
  have hz1 (x y : F) : Matrix.single i j x * Matrix.single i i y = 0 :=
    Matrix.single_mul_single_of_ne (h := hji) ..
  have hz2 (x y : F) : Matrix.single i i x * Matrix.single j i y = 0 :=
    Matrix.single_mul_single_of_ne (h := hij) ..
  simp only [Matrix.transvection, twoPointDiagonal, mul_add, add_mul, one_mul, mul_one,
    Matrix.single_mul_single_same, hz1, hz2, add_zero]
  ext a k
  simp only [Matrix.add_apply, Matrix.single_apply, Matrix.one_apply]
  split_ifs <;> simp_all <;> field_simp <;> ring

end Langlands.GeneralLinear
