import Langlands.LinearAlgebra.ExteriorPowerTraceDeterminantStatement
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Polynomial

/-!
# Alternating traces of exterior powers: proof

This file proves `Langlands.LinearAlgebra.ExteriorPowerTraceDeterminantStatement`:
`∑_{i=0}^{d} (-1)^i tr(Λ^i A) = det(1 - A)` for an endomorphism `A` of a finite free module
of rank `d`. The trace of `Λ^k A` in the basis of `⋀^k M` by `k`-element subsets of a basis
of `M` is the sum of the principal `k × k` minors of the matrix of `A`
(`trace_exteriorPower_map_eq_sum_minors`), which is the coefficient of `X^k` in
`det(1 + X • A)` (Mathlib's `Matrix.coeff_det_one_add_X_smul_eq_sum_minors`); evaluating
that polynomial at `X = -1` gives `det(1 - A)`.
-/

namespace Langlands.LinearAlgebra

open Polynomial Matrix Module

universe u v

section

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]

/-- The trace of the `k`-th exterior power of an endomorphism `A` is the sum of the principal
`k × k` minors of the matrix of `A` in a basis `b` of `M` indexed by `Fin d`. -/
theorem trace_exteriorPower_map_eq_sum_minors {d : ℕ} (b : Basis (Fin d) R M)
    (A : Module.End R M) (k : ℕ) :
    LinearMap.trace R (⋀[R]^k M) (exteriorPower.map k A) =
      ∑ s ∈ (Finset.univ : Finset (Fin d)).powersetCard k,
        ((LinearMap.toMatrix b b A).submatrix (Subtype.val : s → Fin d)
          (Subtype.val : s → Fin d)).det := by
  classical
  rw [LinearMap.trace_eq_matrix_trace R (b.exteriorPower k), Matrix.trace]
  rw [Finset.sum_subtype ((Finset.univ : Finset (Fin d)).powersetCard k)
    (p := fun s => s ∈ Set.powersetCard (Fin d) k)
    (F := inferInstanceAs (Fintype (Set.powersetCard (Fin d) k))) (fun s => by simp)]
  refine Finset.sum_congr (by ext; simp) fun s _ => ?_
  simp only [Matrix.diag, LinearMap.toMatrix_apply, exteriorPower.basis_repr_apply,
    exteriorPower.basis_apply, exteriorPower.ιMulti_family, exteriorPower.map_apply_ιMulti]
  rw [exteriorPower.ιMultiDual_apply_ιMulti]
  have hs : (s : Finset (Fin d)).card = k := s.2
  set σ := (s : Finset (Fin d)).orderIsoOfFin hs
  have he : (Set.powersetCard.ofFinEmbEquiv.symm s : Fin k → Fin d) =
      fun i => ((σ i : (s : Finset (Fin d))) : Fin d) := by
    funext i
    rw [Set.powersetCard.ofFinEmbEquiv_symm_apply, Finset.coe_orderIsoOfFin_apply]
  rw [he]
  rw [← Matrix.det_submatrix_equiv_self σ.toEquiv, ← Matrix.det_transpose]
  refine congrArg Matrix.det ?_
  ext i j
  simp [Matrix.submatrix_apply, LinearMap.toMatrix_apply, Basis.coord_apply]

end

/-- **Alternating traces of exterior powers.** `∑_{i=0}^{d} (-1)^i tr(Λ^i A) = det(1 - A)`. -/
theorem exteriorPowerTraceDeterminant : ExteriorPowerTraceDeterminantStatement.{u, v} := by
  intro R _ M _ _ _ _ A
  classical
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  set d := Module.finrank R M
  let b := Module.finBasis R M
  set P := LinearMap.toMatrix b b A with hP
  have hdet : LinearMap.det (1 - A) = (det (1 + (X : R[X]) • P.map C)).eval (-1) := by
    rw [← LinearMap.det_toMatrix b, map_sub, LinearMap.toMatrix_one, ← coe_evalRingHom,
      RingHom.map_det]
    congr 1
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [← hP, sub_eq_add_neg]
    · simp [hij, ← hP]
  have hdeg : (det (1 + (X : R[X]) • P.map C)).natDegree < d + 1 := by
    have h := natDegree_det_X_add_C_le P 1
    rw [Matrix.map_one C (map_zero C) (map_one C), add_comm, Fintype.card_fin] at h
    omega
  rw [hdet, eval_eq_sum_range' hdeg]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_det_one_add_X_smul_eq_sum_minors, trace_exteriorPower_map_eq_sum_minors b, mul_comm]

end Langlands.LinearAlgebra
