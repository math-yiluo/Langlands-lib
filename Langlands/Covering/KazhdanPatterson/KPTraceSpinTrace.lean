import Langlands.Covering.KazhdanPatterson.KPTraceCliffordAverage
import Langlands.Covering.KazhdanPatterson.CompactSpinTopology
import Langlands.Algebra.DualExteriorTrace

/-! # The normalized spin trace on the real Clifford spin group -/

namespace Langlands.KazhdanPatterson

open CliffordAlgebra Module
open Langlands.QuadraticForm (CliffordSpinLift cliffordOrthogonalBasis cliffordOrthogonalBasis_apply)
open Langlands.QuadraticForm.CliffordSpinLift

private noncomputable local instance : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
attribute [local instance] starRingOfComm

variable (m : ℕ)

local notation "Q" => (realSpinForm m)
local notation "V" => (Fin m → ℝ)
local notation "B" => (Pi.basisFun ℝ (Fin m))
local notation "E" => (cliffordOrthogonalBasis Q B)
local notation "Spin" => (RealCliffordSpin m)
local notation "A" => (CliffordAlgebra Q)

private noncomputable local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : Module.Finite ℝ A := Module.Finite.of_basis E

theorem continuous_realSpinUnit : Continuous (fun s : Spin => (unit Q s : A)) := by
  have hc : Continuous (fun s : Spin => ((unit Q s : A), realCliffordSpinProjection m s)) :=
    continuous_induced_dom
  exact hc.fst

/-- The normalized spin trace is the scalar part of the Clifford unit. -/
noncomputable def realSpinTrace (s : Spin) : ℝ :=
  realCliffordScalar m (unit Q s)

theorem continuous_realSpinTrace : Continuous (realSpinTrace m) :=
  (IsModuleTopology.continuous_of_linearMap (realCliffordScalar m)).comp (continuous_realSpinUnit m)

@[simp] theorem realSpinTrace_one : realSpinTrace m 1 = 1 := by
  simp [realSpinTrace]

theorem realSpinUnit_reverse (s : Spin) :
    reverse (unit Q s : CliffordAlgebra Q) = ↑(unit Q s)⁻¹ := by
  rw [← one_mul (↑(unit Q s)⁻¹ : CliffordAlgebra Q), ← reverse_mul_unit Q s, mul_assoc,
    Units.mul_inv, mul_one]

@[simp] theorem realSpinTrace_inv (s : Spin) : realSpinTrace m s⁻¹ = realSpinTrace m s := by
  rw [realSpinTrace, map_inv, ← realSpinUnit_reverse, realCliffordScalar_reverse]
  rfl

theorem realClifford_coord (S : Finset (Fin m)) (y : CliffordAlgebra Q) :
    (E).repr y S = realCliffordScalar m (reverse (E S) * y) := by
  rw [realCliffordScalar_pair]
  simp [Finsupp.single_apply]

theorem sum_realClifford_bimult_coord (x y : A) (hx : involute x = x) :
    (∑ S, (E).repr (x * E S * y) S) =
      (2 : ℝ) ^ m * realCliffordScalar m x * realCliffordScalar m y := by
  simp only [realClifford_coord, ← mul_assoc, ← map_sum, ← Finset.sum_mul]
  rw [sum_realClifford_conjugate m x hx, smul_mul_assoc, one_mul, map_smul, smul_eq_mul]

theorem realSpinTrace_mulLeft (s : Spin) :
    LinearMap.trace ℝ A (LinearMap.mulLeft ℝ (unit Q s : A)) =
      (2 : ℝ) ^ m * realSpinTrace m s := by
  rw [LinearMap.trace_eq_matrix_trace ℝ E, Matrix.trace]
  simpa only [Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.mulLeft_apply,
    mul_one, realCliffordScalar_one, realSpinTrace] using
      sum_realClifford_bimult_coord m _ 1 (involute_unit Q s)

theorem realSpinTrace_mul_comm (s t : Spin) : realSpinTrace m (s * t) = realSpinTrace m (t * s) := by
  apply mul_left_cancel₀ (show (2 : ℝ) ^ m ≠ 0 by positivity)
  rw [← realSpinTrace_mulLeft, ← realSpinTrace_mulLeft, map_mul, map_mul, Units.val_mul,
    Units.val_mul, LinearMap.mulLeft_mul, LinearMap.mulLeft_mul]
  exact LinearMap.trace_mul_comm ℝ (LinearMap.mulLeft ℝ (unit Q s : A))
    (LinearMap.mulLeft ℝ (unit Q t : A))

theorem realSpinTrace_abs_le (s : Spin) : |realSpinTrace m s| ≤ 1 := by
  let x : A := unit Q s
  have h : ∑ S, (E).repr x S * (E).repr x S = 1 := by
    rw [← realCliffordScalar_pair, reverse_mul_unit Q s, realCliffordScalar_one]
  have hle := Finset.single_le_sum (f := fun S => (E).repr x S * (E).repr x S)
    (fun S _ => mul_self_nonneg _) (Finset.mem_univ ∅)
  rw [h] at hle
  change realSpinTrace m s * realSpinTrace m s ≤ 1 at hle
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

private theorem spin_conj_monomial (s : Spin) (S : Finset (Fin m)) :
    (unit Q s : CliffordAlgebra Q) * E S * ↑(unit Q s)⁻¹ =
      cliffordOrthogonalBasis Q ((B).map (vectorAction Q s)) S := by
  have ho : ∀ i j, i ≠ j → QuadraticMap.polar Q (((B).map (vectorAction Q s)) i)
      (((B).map (vectorAction Q s)) j) = 0 := by
    intro i j hij
    rw [Basis.map_apply, Basis.map_apply, QuadraticMap.polar, ← map_add,
      vectorAction_preserves, vectorAction_preserves, vectorAction_preserves]
    exact realSpinForm_basis_orthogonal m i j hij
  rw [cliffordOrthogonalBasis_apply Q _ ho,
    cliffordOrthogonalBasis_apply Q B (realSpinForm_basis_orthogonal m)]
  generalize S.sort = l
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [mul_assoc] at ih
    rw [List.map_cons, List.prod_cons, ← mul_assoc, unit_mul_vector, mul_assoc, mul_assoc,
      ih, List.map_cons, List.prod_cons, Basis.map_apply]

private theorem realExterior_coord (b : Basis (Fin m) ℝ V) (S : Finset (Fin m))
    (v : Fin S.card → V) :
    b.ExteriorAlgebra.repr (ExteriorAlgebra.ιMulti ℝ S.card v) S =
      (Matrix.of fun i j => b.coord (Finset.orderEmbOfFin S rfl j) (v i)).det := by
  have hmem : ExteriorAlgebra.ιMulti ℝ S.card v ∈ ⋀[ℝ]^S.card V :=
    ExteriorAlgebra.ιMulti_range ℝ S.card (Set.mem_range_self v)
  rw [Basis.ExteriorAlgebra, Basis.repr_reindex_apply, Set.powersetCard.prodEquiv_symm_apply,
    DirectSum.IsInternal.collectedBasis_repr_of_mem _ _ hmem, exteriorPower.basis_repr_apply,
    show (⟨ExteriorAlgebra.ιMulti ℝ S.card v, hmem⟩ : ⋀[ℝ]^S.card V) =
      exteriorPower.ιMulti ℝ S.card v from rfl, exteriorPower.ιMultiDual_apply_ιMulti]
  rfl

private theorem clifford_minor (b : Basis (Fin m) ℝ V) (f : V ≃ₗ[ℝ] V) (S : Finset (Fin m)) :
    (cliffordOrthogonalBasis Q b).repr (cliffordOrthogonalBasis Q (b.map f) S) S =
      ((LinearMap.toMatrix b b f.toLinearMap).submatrix ((↑) : S → Fin m)
        ((↑) : S → Fin m)).det := by
  change b.ExteriorAlgebra.repr (equivExterior Q
    ((equivExterior Q).symm ((b.map f).ExteriorAlgebra S))) S = _
  rw [LinearEquiv.apply_symm_apply, ExteriorAlgebra.basis_apply]
  change b.ExteriorAlgebra.repr
    (ExteriorAlgebra.ιMulti ℝ S.card (b.map f ∘ S.orderEmbOfFin rfl)) S = _
  rw [realExterior_coord]
  let e := Finset.orderIsoOfFin S rfl
  have h : (Matrix.of fun i j => b.coord (Finset.orderEmbOfFin S rfl j)
      ((b.map f ∘ Finset.orderEmbOfFin S rfl) i)) =
      ((LinearMap.toMatrix b b f.toLinearMap).submatrix ((↑) : S → Fin m)
        ((↑) : S → Fin m)).transpose.submatrix e.toEquiv e.toEquiv := by
    ext i j
    simp [LinearMap.toMatrix_apply, Basis.coord_apply, e, Finset.coe_orderIsoOfFin_apply]
  rw [h, Matrix.det_submatrix_equiv_self, Matrix.det_transpose]

/-- The determinant of one plus the projected rotation is the Clifford dimension
times the square of the normalized spin trace. -/
theorem det_one_add_realCliffordSpinProjection (s : Spin) :
    (1 + (realCliffordSpinProjection m s).val).det = (2 : ℝ) ^ m * realSpinTrace m s ^ 2 := by
  rw [CliffordWigner.det_one_add_eq_sum_minors, sq, ← mul_assoc, realSpinTrace]
  conv_rhs =>
    rhs
    rw [← realCliffordScalar_reverse, realSpinUnit_reverse]
  rw [← sum_realClifford_bimult_coord m _ _ (involute_unit Q s)]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [spin_conj_monomial, clifford_minor, LinearMap.toMatrix_eq_toMatrix',
    realCliffordSpinProjection_val]

end Langlands.KazhdanPatterson
