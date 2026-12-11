import Langlands.Algebra.DualExteriorCAR
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Determinant

/-!
# The trace of `Λ f` and the supertrace on `Λ L^*`

For an endomorphism `f` of a finite-dimensional complex vector space `V`, the trace of the
induced algebra endomorphism `Λ f` of the exterior algebra `Λ V` is `det (1 + f)`: in the basis
of `Λ V` attached to a basis of `V`, the diagonal coefficients of `Λ f` are the principal minors
of the matrix of `f`, and `det (1 + M)` is the sum of the principal minors of `M`.
On `Λ L^*`, with the grade involution `γ`, this gives the supertrace formula
`tr(γ Λ(Q^*) Λ(h^*)) = det (1 - h Q)`.

See `DualExteriorTrace.md`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.CliffordWigner

open Module

section Minors

/-- `det (1 + M) = ∑_S det M_SS`, the sum over all principal minors. -/
theorem det_one_add_eq_sum_minors {R : Type*} [CommRing R] {n : Type*} [Fintype n]
    [DecidableEq n] (M : Matrix n n R) :
    (1 + M).det = ∑ s : Finset n, (M.submatrix ((↑) : s → n) ((↑) : s → n)).det := by
  let D := (Matrix.detRowAlternating : (n → R) [⋀^n]→ₗ[R] R)
  rw [add_comm]
  change D (fun i => M i + (1 : Matrix n n R) i) = _
  rw [show (fun i ↦ M i + (1 : Matrix n n R) i) = (fun i => M i) + (fun i => (1 : Matrix n n R) i)
    from rfl, D.map_add_univ]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Matrix.det_piecewise_one_eq_submatrix_det]
  rfl

end Minors

section Trace

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {I : Type*} [LinearOrder I]

/-- The coefficient at `S` of a product `v₀ ∧ ⋯ ∧ v_{q-1}` (`q = #S`) in the basis of `Λ V`
attached to `b` is the determinant of the coordinates `b^{s_j}(vᵢ)`, `s₀ < ⋯ < s_{q-1}` the
elements of `S`. -/
theorem basis_exteriorAlgebra_repr_ιMulti (b : Basis I ℂ V) (S : Finset I)
    (v : Fin S.card → V) :
    b.ExteriorAlgebra.repr (ExteriorAlgebra.ιMulti ℂ S.card v) S =
      (Matrix.of fun i j => b.coord (Finset.orderEmbOfFin S rfl j) (v i)).det := by
  have hmem : ExteriorAlgebra.ιMulti ℂ S.card v ∈ ⋀[ℂ]^S.card V :=
    ExteriorAlgebra.ιMulti_range ℂ S.card (Set.mem_range_self v)
  rw [Basis.ExteriorAlgebra, Basis.repr_reindex_apply, Set.powersetCard.prodEquiv_symm_apply,
    DirectSum.IsInternal.collectedBasis_repr_of_mem _ _ hmem, exteriorPower.basis_repr_apply,
    show (⟨ExteriorAlgebra.ιMulti ℂ S.card v, hmem⟩ : ⋀[ℂ]^S.card V) =
      exteriorPower.ιMulti ℂ S.card v from rfl, exteriorPower.ιMultiDual_apply_ιMulti]
  rfl

/-- The basis vector of `Λ V` at `S` is `b_{s₀} ∧ ⋯ ∧ b_{s_{q-1}}`, `s₀ < ⋯ < s_{q-1}` the
elements of `S`. -/
theorem basis_exteriorAlgebra_apply (b : Basis I ℂ V) (S : Finset I) :
    b.ExteriorAlgebra S = ExteriorAlgebra.ιMulti ℂ S.card (b ∘ Finset.orderEmbOfFin S rfl) := by
  rw [ExteriorAlgebra.basis_apply]
  rfl

/-- The diagonal coefficients of `Λ f` in the basis of `Λ V` attached to a basis of `V` are
the principal minors of the matrix of `f`. -/
theorem basis_exteriorAlgebra_repr_map_self [Fintype I] (b : Basis I ℂ V) (f : V →ₗ[ℂ] V)
    (S : Finset I) :
    b.ExteriorAlgebra.repr (ExteriorAlgebra.map f (b.ExteriorAlgebra S)) S =
      ((LinearMap.toMatrix b b f).submatrix ((↑) : S → I) ((↑) : S → I)).det := by
  rw [basis_exteriorAlgebra_apply, ExteriorAlgebra.map_apply_ιMulti,
    basis_exteriorAlgebra_repr_ιMulti]
  let e := Finset.orderIsoOfFin S rfl
  have h : (Matrix.of fun i j => b.coord (Finset.orderEmbOfFin S rfl j)
      ((f ∘ b ∘ Finset.orderEmbOfFin S rfl) i)) =
      ((LinearMap.toMatrix b b f).submatrix ((↑) : S → I) ((↑) : S → I)).transpose.submatrix
        e.toEquiv e.toEquiv := by
    ext i j
    simp [LinearMap.toMatrix_apply, Basis.coord_apply, e, Finset.coe_orderIsoOfFin_apply]
  rw [h, Matrix.det_submatrix_equiv_self, Matrix.det_transpose]

/-- `tr Λ f = det (1 + f)`. -/
theorem trace_exteriorAlgebra_map [Fintype I] (b : Basis I ℂ V) (f : V →ₗ[ℂ] V) :
    LinearMap.trace ℂ (ExteriorAlgebra ℂ V) (ExteriorAlgebra.map f).toLinearMap =
      (1 + LinearMap.toMatrix b b f).det := by
  rw [LinearMap.trace_eq_matrix_trace ℂ b.ExteriorAlgebra, Matrix.trace,
    det_one_add_eq_sum_minors]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, AlgHom.toLinearMap_apply,
    basis_exteriorAlgebra_repr_map_self]

/-- `tr Λ f = det (1 + f)`, basis-free form. -/
theorem trace_exteriorAlgebra_map' [FiniteDimensional ℂ V] (f : V →ₗ[ℂ] V) :
    LinearMap.trace ℂ (ExteriorAlgebra ℂ V) (ExteriorAlgebra.map f).toLinearMap =
      LinearMap.det (1 + f) := by
  rw [trace_exteriorAlgebra_map (Module.finBasis ℂ V), ← LinearMap.det_toMatrix
    (Module.finBasis ℂ V), map_add, LinearMap.toMatrix_one]

end Trace

section Supertrace

variable {L : Type*} [AddCommGroup L] [Module ℂ L] [FiniteDimensional ℂ L]

/-- `tr Λ(f^*) = det (1 + f)` on `Λ L^*`. -/
theorem trace_transposeMap (f : L →ₗ[ℂ] L) :
    LinearMap.trace ℂ (DualExterior L) (transposeMap f) = LinearMap.det (1 + f) := by
  rw [transposeMap, trace_exteriorAlgebra_map', ← LinearMap.det_dualMap (1 + f)]
  congr 1
  ext φ y
  simp

/-- **The supertrace of `Λ(Q^*) Λ(h^*)`**: `tr(γ Λ(Q^*) Λ(h^*)) = det (1 - h Q)`, `γ` the grade
involution. -/
theorem trace_gradeInv_mul_transposeMap (Q h : L →ₗ[ℂ] L) :
    LinearMap.trace ℂ (DualExterior L) (gradeInv L * transposeMap Q * transposeMap h) =
      LinearMap.det (1 - h ∘ₗ Q) := by
  have hγ : gradeInv L = transposeMap (-LinearMap.id) := by
    have hneg : (-LinearMap.id : L →ₗ[ℂ] L).dualMap = -LinearMap.id := by
      ext φ y
      simp
    rw [gradeInv_eq_map, transposeMap, hneg]
  rw [hγ, transposeMap_comp, transposeMap_comp, trace_transposeMap, sub_eq_add_neg]
  congr 2
  ext y
  simp

end Supertrace

end Langlands.CliffordWigner
