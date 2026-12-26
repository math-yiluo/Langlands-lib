import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # Rational solutions of linear conditions with nonzero determinant

Let `K / F` be a field extension with `F` infinite. If a square matrix over `K` with nonzero
determinant satisfies a family of affine linear conditions with coefficients in `F`, then some
matrix over `F` with nonzero determinant satisfies the same conditions
(`exists_det_ne_zero`). -/

namespace Langlands.LinearAlgebra.RationalNondegenerateMatrix

open MvPolynomial

universe u v w

variable {F : Type u} {K : Type v} [Field F] [Field K] [Algebra F K]
  {n : Type w} [Fintype n] [DecidableEq n]

/-- A matrix over `K` with nonzero determinant satisfying affine linear conditions over `F`
yields a matrix over `F` with nonzero determinant satisfying the same conditions, when `F` is
infinite. -/
theorem exists_det_ne_zero [Infinite F] {ι : Type*} (c : ι → n → n → F) (r : ι → F)
    (M : Matrix n n K) (hM : M.det ≠ 0)
    (h : ∀ i, ∑ k, ∑ l, algebraMap F K (c i k l) * M k l = algebraMap F K (r i)) :
    ∃ A : Matrix n n F, A.det ≠ 0 ∧ ∀ i, ∑ k, ∑ l, c i k l * A k l = r i := by
  classical
  let s : Set K := insert 1 (Set.range fun p : n × n => M p.1 p.2)
  have hs : s.Finite := (Set.finite_range _).insert 1
  let W := Submodule.span F s
  have : FiniteDimensional F W := FiniteDimensional.span_of_finite F hs
  let b := Module.finBasis F W
  have hmem : ∀ k l, M k l ∈ W := fun k l =>
    Submodule.subset_span (Set.mem_insert_of_mem _ ⟨(k, l), rfl⟩)
  have hone : (1 : K) ∈ W := Submodule.subset_span (Set.mem_insert _ _)
  let m := Module.finrank F W
  let coord : Fin m → Matrix n n F := fun j => Matrix.of fun k l => b.repr ⟨M k l, hmem k l⟩ j
  let e : Fin m → F := fun j => b.repr ⟨1, hone⟩ j
  have hexp : ∀ x : W, (x : K) = ∑ j, algebraMap F K (b.repr x j) * (b j : K) := by
    intro x
    conv_lhs => rw [← b.sum_repr x]
    simp only [Submodule.coe_sum, Submodule.coe_smul, Algebra.smul_def]
  have hM' : ∀ k l, M k l = ∑ j, algebraMap F K (coord j k l) * (b j : K) := fun k l =>
    hexp ⟨M k l, hmem k l⟩
  have hone' : (1 : K) = ∑ j, algebraMap F K (e j) * (b j : K) := hexp ⟨1, hone⟩
  -- the conditions in coordinates
  have hc : ∀ i j, ∑ k, ∑ l, c i k l * coord j k l = r i * e j := by
    intro i j
    have hx : (∑ k, ∑ l, c i k l • (⟨M k l, hmem k l⟩ : W)) = r i • (⟨1, hone⟩ : W) := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, Submodule.coe_smul, Algebra.smul_def, mul_one]
      exact h i
    have := congrArg (fun x => b.repr x j) hx
    simpa only [coord, e, Matrix.of_apply, map_sum, map_smul, Finsupp.coe_finsetSum,
      Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul] using this
  -- the polynomial `det (∑ X_j C_j) * ∑ e_j X_j`
  let P : Matrix n n (MvPolynomial (Fin m) F) :=
    Matrix.of fun k l => ∑ j, MvPolynomial.C (coord j k l) * X j
  let L : MvPolynomial (Fin m) F := ∑ j, MvPolynomial.C (e j) * X j
  have hP : P.det * L ≠ 0 := by
    intro h0
    have h1 := congrArg (aeval fun j => (b j : K)) h0
    rw [map_mul, AlgHom.map_det, map_zero] at h1
    have hPM : (aeval fun j => (b j : K)).mapMatrix P = M := by
      ext k l
      simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, P, Matrix.of_apply, map_sum, map_mul,
        aeval_C, aeval_X]
      exact (hM' k l).symm
    have hL : aeval (fun j => (b j : K)) L = 1 := by
      simp only [L, map_sum, map_mul, aeval_C, aeval_X]
      exact hone'.symm
    rw [hPM, hL, mul_one] at h1
    exact hM h1
  obtain ⟨a, ha⟩ : ∃ a : Fin m → F, eval a (P.det * L) ≠ 0 := by
    by_contra! hall
    exact hP (MvPolynomial.funext fun a => by rw [hall a, map_zero])
  rw [map_mul] at ha
  set t := eval a L with ht
  have htne : t ≠ 0 := right_ne_zero_of_mul ha
  have hdet : eval a P.det = (∑ j, a j • coord j).det := by
    rw [RingHom.map_det]
    congr 1
    ext k l
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, P, Matrix.of_apply, map_sum, map_mul,
      eval_C, eval_X, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, coord]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  refine ⟨t⁻¹ • ∑ j, a j • coord j, ?_, fun i => ?_⟩
  · rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero htne)) (hdet ▸ left_ne_zero_of_mul ha)
  · have hte : t = ∑ j, e j * a j := by
      simp only [ht, L, map_sum, map_mul, eval_C, eval_X]
    simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    calc ∑ k, ∑ l, c i k l * (t⁻¹ * ∑ j, a j * coord j k l)
        = ∑ k, ∑ l, ∑ j, t⁻¹ * (a j * (c i k l * coord j k l)) := by
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
            Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ k, ∑ j, ∑ l, t⁻¹ * (a j * (c i k l * coord j k l)) :=
          Finset.sum_congr rfl fun k _ => Finset.sum_comm
      _ = ∑ j, ∑ k, ∑ l, t⁻¹ * (a j * (c i k l * coord j k l)) := Finset.sum_comm
      _ = t⁻¹ * ∑ j, a j * ∑ k, ∑ l, c i k l * coord j k l := by
          simp only [Finset.mul_sum]
      _ = t⁻¹ * (r i * t) := by
          rw [hte]
          simp only [hc, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = r i := by field_simp
