import Langlands.Algebra.HarishChandra.RootChartInvariance
import Langlands.Algebra.SymmetricAlgebraHomogeneous
import Langlands.Algebra.SymmetricDerivation
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-! # Polynomial coordinates from a nondegenerate form -/

set_option autoImplicit false

noncomputable section

open MvPolynomial

namespace Langlands.Algebra.HarishChandra

open SymmetricGrading

namespace SymmetricPolynomialCoordinates

variable {k V ι : Type*} [Field k] [AddCommGroup V] [Module k V]
  [Fintype ι] [DecidableEq ι]

variable (b : Module.Basis ι k V)

omit [DecidableEq ι] in
theorem equivMvPolynomial_ι (x : V) :
    SymmetricAlgebra.equivMvPolynomial b (SymmetricAlgebra.ι k V x) =
      ∑ i, C (b.repr x i) * X i := by
  conv_lhs => rw [← b.sum_repr x]
  simp only [map_sum, map_smul, Algebra.smul_def, map_mul, AlgEquiv.commutes,
    SymmetricAlgebra.equivMvPolynomial_ι_apply, MvPolynomial.algebraMap_eq]

/-- Polynomial coordinates on the Lie algebra itself, using a bilinear form
to identify it with its dual. -/
def formEquiv (B : LinearMap.BilinForm k V) (hB : B.Nondegenerate) :
    SymmetricAlgebra k V ≃ₐ[k] MvPolynomial ι k :=
  SymmetricAlgebra.equivMvPolynomial (B.dualBasis hB b)

@[simp] theorem formEquiv_ι (B : LinearMap.BilinForm k V) (hB : B.Nondegenerate) (x : V) :
    formEquiv b B hB (SymmetricAlgebra.ι k V x) = ∑ i, C (B x (b i)) * X i := by
  simp [formEquiv, equivMvPolynomial_ι]

theorem eval_formEquiv (B : LinearMap.BilinForm k V) (hB : B.Nondegenerate)
    (p : SymmetricAlgebra k V) (v : ι → k) :
    (formEquiv b B hB p).eval v =
      SymmetricAlgebra.lift (B.flip (b.equivFun.symm v)) p := by
  have he : (aeval v).comp (formEquiv b B hB).toAlgHom =
      SymmetricAlgebra.lift (B.flip (b.equivFun.symm v)) := by
    apply SymmetricAlgebra.algHom_ext
    apply LinearMap.ext
    intro x
    change aeval v (formEquiv b B hB (SymmetricAlgebra.ι k V x)) =
      SymmetricAlgebra.lift (B.flip (b.equivFun.symm v)) (SymmetricAlgebra.ι k V x)
    rw [SymmetricAlgebra.lift_ι_apply]
    change _ = B x (b.equivFun.symm v)
    simp only [formEquiv_ι, map_sum, map_mul, aeval_C, Algebra.algebraMap_self,
      RingHom.id_apply, aeval_X, Module.Basis.equivFun_symm_apply, map_smul, smul_eq_mul, mul_comm]
  exact AlgHom.congr_fun he p

omit [DecidableEq ι] in
/-- The polynomial coordinates preserve the grading of the symmetric algebra. -/
theorem isHomogeneous_equivMvPolynomial {d : ℕ} {p : SymmetricAlgebra k V}
    (hp : p ∈ homogeneousSpan k V d) :
    (SymmetricAlgebra.equivMvPolynomial b p).IsHomogeneous d := by
  classical
  let e := SymmetricAlgebra.equivMvPolynomial b
  have hι (x : V) : (e (SymmetricAlgebra.ι k V x)).IsHomogeneous 1 := by
    rw [equivMvPolynomial_ι]
    exact IsHomogeneous.sum _ _ _ (fun i _ => isHomogeneous_C_mul_X _ _)
  have hprod (l : List V) : (e ((l.map (SymmetricAlgebra.ι k V)).prod)).IsHomogeneous l.length := by
    induction l with
    | nil => simpa [e] using (isHomogeneous_C ι (1 : k))
    | cons x l ih =>
      simp only [List.map_cons, List.prod_cons, map_mul, List.length_cons]
      simpa only [Nat.add_comm] using (hι x).mul ih
  change e p ∈ homogeneousSubmodule ι k d
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨l, hl, rfl⟩ := hp
    exact hl ▸ hprod l
  | zero => simp
  | add p q _ _ hp hq => exact map_add e p q ▸ (homogeneousSubmodule ι k d).add_mem hp hq
  | smul a p _ hp => exact map_smul e a p ▸ (homogeneousSubmodule ι k d).smul_mem a hp

omit [Fintype ι] in
theorem symm_mem_homogeneousSpan {d : ℕ} {p : MvPolynomial ι k}
    (hp : p.IsHomogeneous d) :
    (SymmetricAlgebra.equivMvPolynomial b).symm p ∈ homogeneousSpan k V d := by
  classical
  let e := (SymmetricAlgebra.equivMvPolynomial b).symm
  have hpow (i : ι) (n : ℕ) :
      (SymmetricAlgebra.ι k V (b i)) ^ n ∈ homogeneousSpan k V n := by
    simpa [List.map_replicate, List.prod_replicate] using
      prod_mem_homogeneousSpan k V (List.replicate n (b i))
  have hprod (s : ι →₀ ℕ) (I : Finset ι) :
      (∏ i ∈ I, (SymmetricAlgebra.ι k V (b i)) ^ s i) ∈
        homogeneousSpan k V (∑ i ∈ I, s i) := by
    induction I using Finset.induction_on with
    | empty => simpa using algebraMap_mem_homogeneousSpan_zero k V 1
    | insert i I hi hI =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      exact mul_mem_homogeneousSpan k V (hpow i (s i)) hI
  change e p ∈ homogeneousSpan k V d
  rw [MvPolynomial.as_sum p, map_sum]
  apply Submodule.sum_mem
  intro s hs
  have hd : s.degree = d := by
    by_contra hn
    exact (mem_support_iff.mp hs) (hp.coeff_eq_zero hn)
  rw [monomial_eq, map_mul]
  rw [show e (C (p.coeff s)) = algebraMap k (SymmetricAlgebra k V) (p.coeff s)
    from e.commutes _, ← hd, Finsupp.degree_apply]
  simpa only [Finsupp.prod, map_prod, map_pow, e, SymmetricAlgebra.equivMvPolynomial_symm_X,
    ← Algebra.smul_def] using
    (homogeneousSpan k V _).smul_mem (p.coeff s) (hprod s s.support)

end SymmetricPolynomialCoordinates

open LieRootChart SymmetricPolynomialCoordinates

variable {k L ι : Type*} [Field k] [LieRing L] [LieAlgebra k L]
  [Fintype ι] [DecidableEq ι]

/-- The derivative of the adjoint vector field on polynomial functions
corresponds to the negative adjoint derivation on the symmetric algebra. -/
theorem adjointDerivation_formEquiv (D : LieRootChart.Data k L ι)
    (B : LinearMap.BilinForm k L) (hB : B.Nondegenerate)
    (hInv : ∀ x y z : L, B ⁅x, y⁆ z = B x ⁅y, z⁆)
    (x : L) (p : SymmetricAlgebra k L) :
    D.adjointDerivation x (formEquiv D.basis B hB p) =
      -formEquiv D.basis B hB (SymmetricDerivation.induced (LieAlgebra.ad k L x) p) := by
  let e := formEquiv D.basis B hB
  let E := D.adjointDerivation x
  let T := SymmetricDerivation.induced (LieAlgebra.ad k L x)
  let b := B.dualBasis hB D.basis
  have hι : E.toLinearMap.comp (e.toLinearMap.comp (SymmetricAlgebra.ι k L)) =
      -(e.toLinearMap.comp (T.toLinearMap.comp (SymmetricAlgebra.ι k L))) := by
    apply b.ext
    intro i
    change E (e (SymmetricAlgebra.ι k L (b i))) = -e (T (SymmetricAlgebra.ι k L (b i)))
    have he : e (SymmetricAlgebra.ι k L (b i)) = X i :=
      SymmetricAlgebra.equivMvPolynomial_ι_apply b i
    rw [he, show T (SymmetricAlgebra.ι k L (b i)) = SymmetricAlgebra.ι k L ⁅x, b i⁆
      from SymmetricDerivation.induced_ι _ _, show e _ = _ from formEquiv_ι D.basis B hB _]
    rw [show E (X i) = ∑ j, C (adjointMatrix D.basis x i j) * X j
      from mkDerivation_X _ _ _, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have h : B ⁅x, b i⁆ (D.basis j) = -(adjointMatrix D.basis x i j) := by
      have h' := hInv (b i) x (D.basis j)
      rw [← lie_skew, map_neg, LinearMap.neg_apply] at h'
      rw [adjointMatrix, LinearMap.toMatrix_apply]
      change B ⁅x, b i⁆ (D.basis j) = -(D.basis.repr ⁅x, D.basis j⁆ i)
      have hcoord (z : L) : B (b i) z = D.basis.repr z i := by
        let : FiniteDimensional k L := D.basis.finiteDimensional_of_finite
        change B ((B.toDual hB).symm (D.basis.dualBasis i)) z = _
        rw [B.apply_toDual_symm_apply, Module.Basis.coe_dualBasis, Module.Basis.coord_apply]
      rw [hcoord] at h'
      exact neg_eq_iff_eq_neg.mp h'
    simp [h]
  change E (e p) = -e (T p)
  induction p using SymmetricAlgebra.induction with
  | algebraMap a => simp [AlgEquiv.commutes]
  | add p q hp hq => simp only [map_add, hp, hq, neg_add_rev, add_comm]
  | ι y => exact DFunLike.congr_fun hι y
  | mul p q hp hq => simp only [map_mul, Derivation.leibniz, smul_eq_mul, hp, hq, map_add]; ring

end Langlands.Algebra.HarishChandra
