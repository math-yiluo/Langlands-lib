import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Descent of matrix conjugacy over an infinite field -/

open scoped BigOperators

set_option autoImplicit false

universe u v w

namespace Langlands.LinearAlgebra

/-- An invertible intertwiner between scalar extensions of two square matrices over an
infinite field implies the existence of an invertible intertwiner over the field itself. -/
theorem exists_units_intertwiner_of_map
    {F : Type u} {L : Type v} [Field F] [Infinite F] [Field L]
    {ι : Type w} [Fintype ι] [DecidableEq ι] (f : F →+* L)
    {X Y : Matrix ι ι F} (Z : (Matrix ι ι L)ˣ)
    (hZ : X.map f * (Z : Matrix ι ι L) = (Z : Matrix ι ι L) * Y.map f) :
    ∃ W : (Matrix ι ι F)ˣ, X * (W : Matrix ι ι F) = (W : Matrix ι ι F) * Y := by
  classical
  let : Algebra F L := f.toAlgebra
  let basis := Module.Free.chooseBasis F L
  let coefficients : Module.Free.ChooseBasisIndex F L → Matrix ι ι F :=
    fun r => Matrix.of fun i j => basis.coord r ((Z : Matrix ι ι L) i j)
  have hcoeff r : X * coefficients r = coefficients r * Y := by
    have hleft (a : F) (z : L) : basis.coord r (f a * z) = a * basis.coord r z := by
      change basis.coord r (a • z) = _
      rw [map_smul, smul_eq_mul]
    have hright (a : F) (z : L) : basis.coord r (z * f a) = basis.coord r z * a := by
      rw [mul_comm z, hleft, mul_comm a]
    ext i j
    have hij := congrArg (fun M : Matrix ι ι L => basis.coord r (M i j)) hZ
    simpa only [Matrix.mul_apply, Matrix.map_apply, coefficients, Matrix.of_apply,
      map_sum, hleft, hright] using hij
  let support := (Finset.univ : Finset (ι × ι)).biUnion fun ij =>
    (basis.repr ((Z : Matrix ι ι L) ij.1 ij.2)).support
  let M : Matrix ι ι (MvPolynomial (Module.Free.ChooseBasisIndex F L) F) :=
    Matrix.of fun i j => ∑ r ∈ support, MvPolynomial.X r * MvPolynomial.C (coefficients r i j)
  have hspecialize : M.map (MvPolynomial.eval₂Hom f basis) = (Z : Matrix ι ι L) := by
    ext i j
    let z := (Z : Matrix ι ι L) i j
    have hz : (basis.repr z).support ⊆ support := fun _ h =>
      Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _, h⟩
    simp only [M, Matrix.map_apply, Matrix.of_apply, map_sum, map_mul, MvPolynomial.eval₂Hom_X',
      MvPolynomial.eval₂Hom_C, coefficients, Module.Basis.coord_apply]
    change (∑ r ∈ support, basis r * f (basis.repr z r)) = z
    calc
      (∑ r ∈ support, basis r * f (basis.repr z r)) =
          ∑ r ∈ support, basis.repr z r • basis r := by
        apply Finset.sum_congr rfl
        intro r _
        exact mul_comm _ _
      _ = z := by
        exact (Finsupp.sum_of_support_subset (basis.repr z) hz (fun r c => c • basis r)
          (fun r _ => zero_smul F (basis r))).symm.trans (basis.linearCombination_repr z)
  have hdet : M.det ≠ 0 := by
    intro h
    apply (Matrix.isUnits_det_units Z).ne_zero
    rw [← hspecialize]
    change ((MvPolynomial.eval₂Hom f basis).mapMatrix M).det = 0
    rw [← RingHom.map_det, h, map_zero]
  have hnonzero : ∃ t, MvPolynomial.eval t M.det ≠ 0 := by
    by_contra! h
    apply hdet
    apply MvPolynomial.funext
    intro t
    rw [map_zero, h t]
  obtain ⟨t, ht⟩ := hnonzero
  let W₀ := ∑ r ∈ support, t r • coefficients r
  have heval : M.map (MvPolynomial.eval t) = W₀ := by
    ext i j
    simp only [M, W₀, Matrix.map_apply, Matrix.of_apply, map_sum, map_mul,
      MvPolynomial.eval_X, MvPolynomial.eval_C, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hW₀ : IsUnit W₀ := (Matrix.isUnit_iff_isUnit_det _).2
    (isUnit_iff_ne_zero.mpr (by
      rw [← heval]
      change ((MvPolynomial.eval t).mapMatrix M).det ≠ 0
      rwa [← RingHom.map_det]))
  obtain ⟨W, hW⟩ := hW₀
  refine ⟨W, ?_⟩
  rw [hW]
  dsimp only [W₀]
  rw [Matrix.mul_sum, Matrix.sum_mul]
  simp only [Matrix.mul_smul, Matrix.smul_mul, hcoeff]

end Langlands.LinearAlgebra
