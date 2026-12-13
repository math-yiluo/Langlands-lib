import Langlands.Representation.RealReductive.CartanInvariantEigenvectors

/-! # Joint generalized eigenspaces for a possibly singular Cartan parameter -/
noncomputable section

set_option autoImplicit false

open Finset Polynomial
open scoped BigOperators Polynomial

namespace Langlands.RealReductive

variable {W A k M : Type*} [Fintype W] [CommRing A]
variable [Field k] [Algebra k A] [AddCommGroup M] [Module k M] [Module A M]
  [IsScalarTower k A M]

open scoped Classical

/-- For a finite group of algebra automorphisms, the invariant eigenvalue
equations with parameter `χ` on `m`. -/
def IsInvariantCartanEigenvector [Group W] (action : W →* A ≃ₐ[k] A) (χ : A →ₐ[k] k)
    (m : M) : Prop := ∀ b : A, (∀ j, action j b = b) → b • m = χ b • m

variable [Group W] (action : W →* A ≃ₐ[k] A) (χ : A →ₐ[k] k) (m : M)

/-- An operator vanishing on the whole orbit is nilpotent on `m`, with
exponent at most the group order. -/
theorem pow_smul_eq_zero_of_vanish_on_cartanOrbit
    (heigen : IsInvariantCartanEigenvector action χ m)
    (a : A) (ha : ∀ j, χ (action j a) = 0) : a ^ Fintype.card W • m = 0 := by
  let p := Lagrange.nodal univ (fun j => action j a)
  have hp_map (g : W) : p.map (action g).toRingHom = p := by
    simp only [p, Lagrange.nodal, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
    exact Fintype.prod_equiv (Equiv.mulLeft g) _ _ fun j => by simp [map_mul, AlgEquiv.mul_apply]
  have hcoeff (i : ℕ) : p.coeff i • m = χ (p.coeff i) • m := by
    apply heigen
    intro g
    simpa using congrArg (fun r : A[X] => r.coeff i) (hp_map g)
  have hp_eval : p.eval a = 0 := by
    simpa [p] using Lagrange.eval_nodal_at_node (v := fun j => action j a) (mem_univ (1 : W))
  have hp : p.eval a • m = aeval a (p.map χ.toRingHom) • m := by
    rw [eval_eq_sum_range, aeval_eq_sum_range' (lt_of_le_of_lt natDegree_map_le (Nat.lt_succ_self _))]
    simp only [sum_smul, coeff_map, AlgHom.toRingHom_eq_coe]
    refine sum_congr rfl fun i _ => ?_
    change (p.coeff i * a ^ i) • m = (χ (p.coeff i) • a ^ i) • m
    rw [mul_comm (p.coeff i), mul_smul, hcoeff, ← algebraMap_smul A (χ (p.coeff i)),
      ← mul_smul, mul_comm, Algebra.smul_def (χ (p.coeff i))]
  rw [hp_eval, zero_smul] at hp
  simpa [p, Lagrange.nodal, Polynomial.map_prod, ha] using hp.symm

private theorem exists_cartanOrbitIndicator (s : Finset (A →ₐ[k] k)) (ψ : A →ₐ[k] k) :
    ∃ a : A, ψ a = 1 ∧ ∀ φ ∈ s, φ ≠ ψ → φ a = 0 := by
  have h (φ : A →ₐ[k] k) : ∃ a : A, ψ a = 1 ∧ (φ ≠ ψ → φ a = 0) := by
    by_cases hφ : φ = ψ
    · exact ⟨1, map_one _, fun h => (h hφ).elim⟩
    obtain ⟨x, hx⟩ : ∃ x, ψ x ≠ φ x := by
      by_contra! h
      exact hφ (AlgHom.ext (fun x => (h x).symm))
    refine ⟨(ψ x - φ x)⁻¹ • (x - algebraMap k A (φ x)), ?_, fun _ => ?_⟩
    · simp [smul_eq_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hx)]
    · simp
  choose a ha hb using h
  refine ⟨∏ φ ∈ s, a φ, by simp [ha], ?_⟩
  intro φ hφ hn
  rw [map_prod]
  exact prod_eq_zero hφ (hb φ hn)

/-- Decompose into joint generalized eigenvectors indexed by distinct orbit
characters. Each operator in the corresponding kernel kills its component
after raising it to the group order. -/
theorem exists_sum_joint_generalizedEigenvectors_of_invariant_eigen
    (heigen : IsInvariantCartanEigenvector action χ m) :
    let s := univ.image fun w : W => χ.comp (action w).toAlgHom
    ∃ v : (A →ₐ[k] k) → M, (∑ ψ ∈ s, v ψ) = m ∧
      ∀ ψ ∈ s, ∀ a : A, ψ a = 0 → a ^ Fintype.card W • v ψ = 0 := by
  intro s
  let N := Fintype.card W
  choose p hp hz using exists_cartanOrbitIndicator s
  let d := ∑ ψ ∈ s, (p ψ) ^ N
  have hm (w : W) : χ.comp (action w).toAlgHom ∈ s := mem_image_of_mem _ (mem_univ _)
  have hd (φ : A →ₐ[k] k) (hφ : φ ∈ s) : φ d = 1 := by
    unfold d
    rw [map_sum, sum_eq_single_of_mem φ hφ]
    · rw [map_pow, hp, one_pow]
    · intro ψ _ hψ
      rw [map_pow, hz ψ φ hφ (Ne.symm hψ), zero_pow (show N ≠ 0 from Fintype.card_ne_zero)]
  have hnil := pow_smul_eq_zero_of_vanish_on_cartanOrbit action χ m heigen (1 - d) (fun w => by
    rw [map_sub, map_one, map_sub, map_one, sub_eq_zero]
    exact (hd _ (hm w)).symm)
  let t := ∑ n ∈ range N, (1 - d) ^ n
  have ht : d * t = 1 - (1 - d) ^ N := by
    simpa only [sub_sub_cancel] using mul_neg_geom_sum (1 - d) N
  refine ⟨fun ψ => (p ψ ^ N * t) • m, ?_, ?_⟩
  · rw [← sum_smul, ← sum_mul]
    change (d * t) • m = m
    rw [ht, sub_smul, one_smul, hnil, sub_zero]
  · intro ψ _ a ha
    have he := pow_smul_eq_zero_of_vanish_on_cartanOrbit action χ m heigen (a * p ψ) (fun w => by
      let φ := χ.comp (action w).toAlgHom
      change φ (a * p ψ) = 0
      rw [map_mul]
      by_cases hw : φ = ψ
      · rw [hw, ha, zero_mul]
      · rw [hz ψ φ (hm w) hw, mul_zero])
    rw [← mul_smul, ← mul_assoc, ← mul_pow, mul_comm, mul_smul, he, smul_zero]

end Langlands.RealReductive
