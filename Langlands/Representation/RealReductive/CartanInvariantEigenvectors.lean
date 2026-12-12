import Mathlib.LinearAlgebra.Lagrange

/-! # Joint eigenspaces of invariant Cartan operators -/

noncomputable section

set_option autoImplicit false

open Finset Polynomial
open scoped BigOperators Polynomial

namespace Langlands.RealReductive

variable {W A k M : Type*} [Fintype W] [CommRing A]

/-- Sum of the nodal polynomials obtained by omitting one orbit index, weighted
by the corresponding values of a second operator. -/
def cartanWeightedOrbitPolynomial (nodes values : W → A) : A[X] := by
  classical
  exact ∑ j, C (values j) * Lagrange.nodal (univ.erase j) nodes

open Classical in
private theorem eval_cartanWeightedOrbitPolynomial (nodes values : W → A) (j : W) :
    (cartanWeightedOrbitPolynomial nodes values).eval (nodes j) =
      values j * ∏ i ∈ univ.erase j, (nodes j - nodes i) := by
  classical
  unfold cartanWeightedOrbitPolynomial
  rw [eval_finsetSum, sum_eq_single j]
  · simp [Lagrange.eval_nodal]
  · intro i _ hij
    rw [eval_mul, Lagrange.eval_nodal]
    have hzero : (∏ h ∈ univ.erase i, (nodes j - nodes h)) = 0 :=
      prod_eq_zero (by simp [Ne.symm hij] : j ∈ univ.erase i) (sub_self _)
    rw [hzero, mul_zero]
  · simp

private theorem map_cartanWeightedOrbitPolynomial {B : Type*} [CommRing B]
    (χ : A →+* B) (nodes values : W → A) :
    (cartanWeightedOrbitPolynomial nodes values).map χ =
      cartanWeightedOrbitPolynomial (fun j => χ (nodes j)) (fun j => χ (values j)) := by
  classical
  simp [cartanWeightedOrbitPolynomial, Lagrange.nodal, Polynomial.map_sum, Polynomial.map_prod]

private theorem cartanWeightedOrbitPolynomial_reindex
    (e : W ≃ W) (nodes values : W → A) :
    cartanWeightedOrbitPolynomial (nodes ∘ e) (values ∘ e) =
      cartanWeightedOrbitPolynomial nodes values := by
  classical
  unfold cartanWeightedOrbitPolynomial
  refine sum_equiv e (by simp) fun j _ => ?_
  congr 1
  exact prod_equiv e (by simp) fun i _ => rfl

variable [Field k] [Algebra k A] [AddCommGroup M] [Module k M] [Module A M]
  [IsScalarTower k A M]

private theorem algebra_smul_comm (a : A) (c : k) (m : M) :
    a • c • m = c • a • m := by
  simp only [← algebraMap_smul A c, ← mul_smul, mul_comm a]

private theorem eval_smul_eq_aeval_map_smul (χ : A →ₐ[k] k) (p : A[X]) (a : A) (m : M)
    (hcoeff : ∀ i, p.coeff i • m = χ (p.coeff i) • m) :
    p.eval a • m = aeval a (p.map χ.toRingHom) • m := by
  rw [eval_eq_sum_range, aeval_eq_sum_range' (lt_of_le_of_lt natDegree_map_le (Nat.lt_succ_self _))]
  simp only [sum_smul, coeff_map, AlgHom.toRingHom_eq_coe]
  refine sum_congr rfl fun i _ => ?_
  change (p.coeff i * a ^ i) • m = (χ (p.coeff i) • a ^ i) • m
  rw [mul_comm (p.coeff i), mul_smul, hcoeff, algebra_smul_comm, ← smul_assoc]

private theorem aeval_smul_of_eigen (a : A) (z : k) (m : M) (h : a • m = z • m) (p : k[X]) :
    aeval a p • m = p.eval z • m := by
  have hpow (i : ℕ) : a ^ i • m = z ^ i • m := by
    induction i with
    | zero => simp
    | succ i hi =>
        rw [pow_succ, mul_smul, h, algebra_smul_comm, hi, ← mul_smul, mul_comm z, ← pow_succ]
  rw [aeval_eq_sum_range, eval_eq_sum_range]
  simp only [sum_smul, mul_smul, smul_assoc, hpow]

variable [Group W]

/-- A vector on which the invariant operators act by `χ` splits into joint
eigenvectors for the orbit of `χ` if one operator separates that orbit. -/
theorem exists_sum_joint_eigenvectors_of_invariant_eigen
    (action : W →* A ≃ₐ[k] A) (χ : A →ₐ[k] k) (a : A)
    (hsep : Function.Injective (fun j => χ (action j a))) (m : M)
    (heigen : ∀ b : A, (∀ j, action j b = b) → b • m = χ b • m) :
    ∃ v : W → M, (∑ j, v j) = m ∧
      ∀ j b, b • v j = χ (action j b) • v j := by
  classical
  let nodes (j : W) := action j a
  let z (j : W) := χ (nodes j)
  let p := Lagrange.nodal univ nodes
  let q (b : A) := cartanWeightedOrbitPolynomial nodes (fun j => action j b)
  have hp_map (g : W) : p.map (action g).toRingHom = p := by
    simp only [p, Lagrange.nodal, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
    exact Fintype.prod_equiv (Equiv.mulLeft g) _ _ fun j => by
      simp [nodes, map_mul, AlgEquiv.mul_apply]
  have hq_map (b : A) (g : W) : (q b).map (action g).toRingHom = q b := by
    simp only [q, map_cartanWeightedOrbitPolynomial]
    simpa [nodes, Function.comp_def, map_mul, AlgEquiv.mul_apply] using
      (cartanWeightedOrbitPolynomial_reindex (Equiv.mulLeft g) nodes (fun j => action j b))
  have hcoeff {r : A[X]} (hr : ∀ g, r.map (action g).toRingHom = r) (i : ℕ) :
      r.coeff i • m = χ (r.coeff i) • m := by
    apply heigen
    intro g
    simpa using congrArg (fun r : A[X] => r.coeff i) (hr g)
  have hp_eval : p.eval a = 0 := by
    have h := Lagrange.eval_nodal_at_node (v := nodes) (mem_univ (1 : W))
    simpa [p, nodes] using h
  have hp_ann : aeval a (Lagrange.nodal univ z) • m = 0 := by
    have h := eval_smul_eq_aeval_map_smul χ p a m (hcoeff hp_map)
    rw [hp_eval, zero_smul] at h
    simpa [p, z, Lagrange.nodal, Polynomial.map_prod] using h.symm
  let v (j : W) := aeval a (Lagrange.basis univ z j) • m
  have hv_sum : (∑ j, v j) = m := by
    have h := Lagrange.sum_basis (v := z) hsep.injOn (univ_nonempty (α := W))
    rw [show (∑ j, v j) = aeval a (∑ j, Lagrange.basis univ z j) • m by
      simp only [v, map_sum, sum_smul], h, map_one, one_smul]
  have hv_sep (j : W) : a • v j = z j • v j := by
    suffices h : aeval a ((X - C (z j)) * Lagrange.basis univ z j) • m = 0 by
      simpa only [map_mul, map_sub, aeval_X, aeval_C, mul_smul, sub_smul, algebraMap_smul,
        v, sub_eq_zero] using h
    rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div (mem_univ j),
      ← Lagrange.nodal_erase_eq_nodal_div (mem_univ j), mul_left_comm,
      ← Lagrange.nodal_eq_mul_nodal_erase (mem_univ j), map_mul, mul_smul, hp_ann, smul_zero]
  have hv_coeff (j : W) {r : A[X]} (hr : ∀ g, r.map (action g).toRingHom = r) (i : ℕ) :
      r.coeff i • v j = χ (r.coeff i) • v j := by
    simp only [v, ← mul_smul]
    rw [mul_comm, mul_smul, hcoeff hr, algebra_smul_comm]
  have hq_eval (b : A) (j : W) :
      (q b).eval a • v j = (χ (action j b) * ∏ i ∈ univ.erase j, (z j - z i)) • v j := by
    rw [eval_smul_eq_aeval_map_smul χ _ a _ (hv_coeff j (hq_map b)),
      aeval_smul_of_eigen a (z j) (v j) (hv_sep j)]
    simp only [q, map_cartanWeightedOrbitPolynomial]
    exact congrArg (· • v j) (eval_cartanWeightedOrbitPolynomial z (fun i => χ (action i b)) j)
  have hq_one (b : A) : (q b).eval a = b * (q 1).eval a := by
    have hnode : nodes 1 = a := by simp [nodes]
    rw [← hnode]
    simp [q, eval_cartanWeightedOrbitPolynomial]
  refine ⟨v, hv_sum, fun j b => ?_⟩
  let d := ∏ i ∈ univ.erase j, (z j - z i)
  have hd : d ≠ 0 := prod_ne_zero_iff.mpr fun i hi =>
    sub_ne_zero.mpr (fun h => (mem_erase.mp hi).1 (hsep h).symm)
  have hb := hq_eval b j
  rw [hq_one b, mul_smul, hq_eval 1 j, map_one, map_one, one_mul, mul_smul] at hb
  change b • (d • v j) = χ (action j b) • (d • v j) at hb
  rw [algebra_smul_comm, smul_comm (χ (action j b)) d] at hb
  exact (smul_right_injective M hd) hb

end Langlands.RealReductive
