import Langlands.LinearAlgebra.ExteriorPowerAlternatingTraceStatement
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! # Alternating exterior-power traces compute a determinant -/

open scoped BigOperators

namespace Langlands.LinearAlgebra

universe u v

private theorem trace_exteriorPower_eq_sum_minors {𝕜 : Type u} [Field 𝕜] {E : Type v}
    [AddCommGroup E] [Module 𝕜 E] {n : ℕ} (b : Module.Basis (Fin n) 𝕜 E)
    (A : Module.End 𝕜 E) (q : ℕ) :
    LinearMap.trace 𝕜 (⋀[𝕜]^q E) (exteriorPower.map q A) =
      ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard q,
        ((LinearMap.toMatrix b b A).submatrix (Subtype.val : s → Fin n) Subtype.val).det := by
  classical
  let M := LinearMap.toMatrix b b A
  let minor (s : Finset (Fin n)) :=
    (M.submatrix (Subtype.val : s → Fin n) Subtype.val).det
  change _ = ∑ s ∈ Finset.univ.powersetCard q, minor s
  rw [LinearMap.trace_eq_matrix_trace 𝕜 (b.exteriorPower q), Matrix.trace]
  change ∑ s : Set.powersetCard (Fin n) q, _ = _
  have hdiag (s : Set.powersetCard (Fin n) q) :
      LinearMap.toMatrix (b.exteriorPower q) (b.exteriorPower q) (exteriorPower.map q A) s s =
        minor s.val := by
    rw [LinearMap.toMatrix_apply, exteriorPower.basis_apply, exteriorPower.basis_repr_apply,
      exteriorPower.ιMulti_family, exteriorPower.map_apply_ιMulti,
      exteriorPower.ιMultiDual_apply_ιMulti]
    let e := (Set.powersetCard.orderIsoOfFin s).toEquiv
    let N := M.submatrix (Subtype.val : s.val → Fin n) (Subtype.val : s.val → Fin n)
    change _ = N.det
    rw [← Matrix.det_submatrix_equiv_self e N, ← Matrix.det_transpose]
    congr 1
    ext i j
    simp only [Matrix.transpose_apply, Matrix.of_apply, Function.comp_apply,
      Matrix.submatrix_apply, Module.Basis.coord_apply, N, M, LinearMap.toMatrix_apply]
    rfl
  simp_rw [Matrix.diag_apply, hdiag]
  let e : Set.powersetCard (Fin n) q ≃ ↥((Finset.univ : Finset (Fin n)).powersetCard q) :=
    Equiv.subtypeEquivRight (fun s => by simp [Finset.mem_powersetCard])
  calc
    _ = ∑ s : ↥((Finset.univ : Finset (Fin n)).powersetCard q), minor s.val :=
      Fintype.sum_equiv e _ _ fun _ => rfl
    _ = _ := by
      simpa only [Finset.attach_eq_univ] using
        (Finset.sum_attach ((Finset.univ : Finset (Fin n)).powersetCard q) minor)

/-- Expand the characteristic polynomial in principal minors and identify each sum with the
trace in the exterior-power basis. -/
theorem exteriorPowerAlternatingTrace : ExteriorPowerAlternatingTraceStatement.{u, v} := by
  intro 𝕜 _ E _ _ _ A
  classical
  let n := Module.finrank 𝕜 E
  let b := Module.finBasis 𝕜 E
  let M := LinearMap.toMatrix b b A
  have hdegree : M.charpoly.natDegree = n := by simp [M, n, Matrix.charpoly_natDegree_eq_dim]
  have hdet : M.charpoly.eval 1 = LinearMap.det (1 - A) := by
    rw [Matrix.eval_charpoly, map_one, ← LinearMap.det_toMatrix b]
    simp [M]
  rw [← hdet, Polynomial.eval_eq_sum_range, hdegree]
  simp only [one_pow, mul_one]
  rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro q hq
  have hqn : q ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hq)
  simpa only [Nat.succ_sub_one, Fintype.card_fin, trace_exteriorPower_eq_sum_minors b A q] using
    (Matrix.charpoly_coeff_eq_sum_minors M q (by simpa using hqn))

end Langlands.LinearAlgebra
