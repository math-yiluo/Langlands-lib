import Langlands.Covering.KazhdanPatterson.RealCliffordSpin

/-! # Averaging over Euclidean Clifford monomials -/

namespace Langlands.KazhdanPatterson

open CliffordAlgebra
open Langlands.QuadraticForm (cliffordOrthogonalBasis cliffordOrthogonalBasis_apply
  cliffordScalarCoordinate cliffordScalarCoordinate_reverse_mul)

private noncomputable local instance : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)

variable (m : ℕ)

local notation "Q" => (realSpinForm m)
local notation "B" => (Pi.basisFun ℝ (Fin m))
local notation "E" => (cliffordOrthogonalBasis Q B)
local notation "e" => (fun i => ι Q (B i))

/-- The scalar part in the Euclidean Clifford algebra. -/
noncomputable def realCliffordScalar : CliffordAlgebra Q →ₗ[ℝ] ℝ :=
  cliffordScalarCoordinate Q B

@[simp] theorem realCliffordScalar_one : realCliffordScalar m 1 = 1 :=
  QuadraticForm.cliffordScalarCoordinate_one Q B (realSpinForm_basis_orthogonal m)

theorem realCliffordScalar_pair (x y : CliffordAlgebra Q) :
    realCliffordScalar m (reverse x * y) = ∑ S, (E).repr x S * (E).repr y S :=
  cliffordScalarCoordinate_reverse_mul Q B (realSpinForm_basis_orthogonal m)
    (realSpinForm_basis m) x y

@[simp] theorem realCliffordScalar_reverse (x : CliffordAlgebra Q) :
    realCliffordScalar m (reverse x) = realCliffordScalar m x := by
  have h := (realCliffordScalar_pair m x 1).trans
    ((Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans
      (realCliffordScalar_pair m 1 x).symm)
  simpa using h

private theorem reflect_prod (i : Fin m) (l : List (Fin m)) :
    e i * involute (l.map e).prod * e i = ((-1 : ℝ) ^ l.count i) • (l.map e).prod := by
  induction l with
  | nil => simp only [List.map_nil, List.prod_nil, map_one, mul_one, ι_sq_scalar,
      realSpinForm_basis, List.count_nil, pow_zero, one_smul]
  | cons j l ih =>
    have h : e i * involute (e j) = (if i = j then (-1 : ℝ) else 1) • (e j * e i) := by
      rw [involute_ι, mul_neg]
      by_cases hij : i = j
      · simp [hij]
      · rw [ite_eq_right hij, one_smul, ι_mul_ι_comm, realSpinForm_basis_orthogonal m i j hij,
          map_zero, zero_sub, neg_neg]
    rw [List.map_cons, List.prod_cons, map_mul, ← mul_assoc, h, smul_mul_assoc,
      smul_mul_assoc, mul_assoc (e j), mul_assoc (e j), ih, mul_smul_comm, smul_smul]
    by_cases hij : i = j
    · subst j
      simp [pow_succ, mul_comm]
    · simp [hij, Ne.symm hij]

/-- Reflection in a coordinate hyperplane acts diagonally on the Clifford basis. -/
theorem realCliffordScalar_reflect_coord (i : Fin m) (T : Finset (Fin m))
    (x : CliffordAlgebra Q) :
    (E).coord T (e i * involute x * e i) =
      (if i ∈ T then -1 else (1 : ℝ)) * (E).coord T x := by
  have hb (S : Finset (Fin m)) :
      e i * involute (E S) * e i = (if i ∈ S then -1 else (1 : ℝ)) • E S := by
    rw [cliffordOrthogonalBasis_apply Q B (realSpinForm_basis_orthogonal m), reflect_prod]
    by_cases hi : i ∈ S
    · rw [ite_eq_left hi, List.count_eq_one_of_mem (Finset.sort_nodup S (· ≤ ·))
        ((Finset.mem_sort (· ≤ ·)).mpr hi), pow_one]
    · rw [ite_eq_right hi, List.count_eq_zero_of_not_mem (fun h => hi ((Finset.mem_sort _).mp h)),
        pow_zero]
  conv_lhs => rw [← (E).sum_repr x]
  simp only [map_sum, map_smul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
    smul_mul_assoc, hb, smul_eq_mul]
  rw [Finset.sum_eq_single T]
  · simp [mul_comm, Module.Basis.coord_apply]
  · intro S _ hST
    simp [Module.Basis.coord_apply, Ne.symm hST]
  · simp

private theorem conjugate_prod_coord (l : List (Fin m)) (T : Finset (Fin m))
    (x : CliffordAlgebra Q) (hx : involute x = x) :
    (E).coord T (reverse (l.map e).prod * x * (l.map e).prod) =
      (l.map (fun i => if i ∈ T then (-1 : ℝ) else 1)).prod * (E).coord T x := by
  induction l generalizing x with
  | nil => simp
  | cons i l ih =>
    have he : involute (e i * x * e i) = e i * x * e i := by
      rw [map_mul, map_mul, involute_ι, hx, neg_mul, neg_mul_neg]
    have hi := realCliffordScalar_reflect_coord m i T x
    rw [hx] at hi
    rw [List.map_cons, List.prod_cons, reverse.map_mul, reverse_ι,
      show reverse (l.map e).prod * e i * x * (e i * (l.map e).prod) =
        reverse (l.map e).prod * (e i * x * e i) * (l.map e).prod by simp only [mul_assoc],
      ih _ he, hi, List.map_cons, List.prod_cons, mul_left_comm, mul_assoc]

theorem realClifford_conjugate_coord (S T : Finset (Fin m))
    (x : CliffordAlgebra Q) (hx : involute x = x) :
    (E).coord T (reverse (E S) * x * E S) =
      (∏ i ∈ S, if i ∈ T then (-1 : ℝ) else 1) * (E).coord T x := by
  rw [cliffordOrthogonalBasis_apply Q B (realSpinForm_basis_orthogonal m), conjugate_prod_coord m
    _ T x hx, ← List.prod_toFinset _ (Finset.sort_nodup S (· ≤ ·))]
  simp

/-- Summing conjugation by the coordinate monomials retains just the scalar part of
an even element, multiplied by the order of the averaging set. -/
theorem sum_realClifford_conjugate (x : CliffordAlgebra Q) (hx : involute x = x) :
    (∑ S, reverse (E S) * x * E S) = ((2 : ℝ) ^ m * realCliffordScalar m x) •
      (1 : CliffordAlgebra Q) := by
  apply (E).repr.injective
  ext T
  change (E).coord T _ = (E).coord T _
  have hsum := Finset.prod_one_add (f := fun i => if i ∈ T then (-1 : ℝ) else 1) Finset.univ
  rw [Finset.powerset_univ] at hsum
  simp only [map_sum, realClifford_conjugate_coord m _ _ x hx, ← Finset.sum_mul, ← hsum,
    map_smul, smul_eq_mul]
  have hE : E ∅ = 1 := by
    simp [cliffordOrthogonalBasis_apply Q B (realSpinForm_basis_orthogonal m)]
  by_cases hT : T = ∅
  · subst T
    simp [← hE, realCliffordScalar, cliffordScalarCoordinate, one_add_one_eq_two]
  · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hT
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), zero_mul]
    simp [← hE, Module.Basis.coord_apply, hT]

end Langlands.KazhdanPatterson
