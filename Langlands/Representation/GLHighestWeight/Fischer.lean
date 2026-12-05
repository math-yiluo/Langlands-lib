import Langlands.Representation.GLHighestWeight.Model

/-!
# The Fischer bilinear form on the polynomial model

The bilinear form `⟨p, q⟩ = Σ_α p_α q_α α!` on polynomials in finitely many variables, for which
multiplication by `x_v` is adjoint to `∂/∂x_v`. For the right translation derivations `D_Z` of
`Model`, `D_Z` is adjoint to `D_{Zᵀ}` (`fischer_der`). Over `ℚ` the form is positive definite.
-/

noncomputable section

open MvPolynomial

set_option autoImplicit false

namespace Langlands.Representation.GLHighestWeight

section General

variable {σ : Type*} [Fintype σ] {k : Type*} [CommRing k]

/-- The multi-factorial `α! = ∏_v (α v)!` of an exponent vector `α`. -/
def mfact (α : σ →₀ ℕ) : ℕ := ∏ v, (α v).factorial

theorem mfact_pos (α : σ →₀ ℕ) : 0 < mfact α :=
  Finset.prod_pos fun _ _ => Nat.factorial_pos _

theorem mfact_add_single [DecidableEq σ] (α : σ →₀ ℕ) (v : σ) :
    mfact (α + Finsupp.single v 1) = (α v + 1) * mfact α := by
  unfold mfact
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v),
    ← Finset.mul_prod_erase Finset.univ (fun u => (α u).factorial) (Finset.mem_univ v)]
  have : ∏ u ∈ Finset.univ.erase v, ((α + Finsupp.single v 1 : σ →₀ ℕ) u).factorial
      = ∏ u ∈ Finset.univ.erase v, (α u).factorial := by
    refine Finset.prod_congr rfl fun u hu => ?_
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hu), add_zero]
  rw [this, Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ, mul_assoc]

/-- The Fischer bilinear form `⟨p, q⟩ = Σ_α p_α q_α α!`. -/
def fischer (p q : MvPolynomial σ k) : k :=
  ∑ α ∈ p.support, p.coeff α * q.coeff α * (mfact α : k)

theorem fischer_eq_sum {p q : MvPolynomial σ k} {s : Finset (σ →₀ ℕ)} (hs : p.support ⊆ s) :
    fischer p q = ∑ α ∈ s, p.coeff α * q.coeff α * (mfact α : k) := by
  unfold fischer
  refine Finset.sum_subset hs fun α _ hα => ?_
  rw [notMem_support_iff.mp hα]
  simp

theorem fischer_eq_sum' {p q : MvPolynomial σ k} {s : Finset (σ →₀ ℕ)} (hs : q.support ⊆ s) :
    fischer p q = ∑ α ∈ s, p.coeff α * q.coeff α * (mfact α : k) := by
  classical
  rw [fischer_eq_sum (Finset.subset_union_left (s₂ := s))]
  symm
  refine Finset.sum_subset Finset.subset_union_right fun α _ hα => ?_
  rw [notMem_support_iff.mp fun h => hα (hs h)]
  simp

theorem fischer_comm (p q : MvPolynomial σ k) : fischer p q = fischer q p := by
  classical
  rw [fischer_eq_sum (Finset.subset_union_left (s₂ := q.support)),
    fischer_eq_sum (Finset.subset_union_right (s₁ := p.support))]
  refine Finset.sum_congr rfl fun α _ => ?_
  ring

theorem fischer_add_left (p p' q : MvPolynomial σ k) :
    fischer (p + p') q = fischer p q + fischer p' q := by
  classical
  rw [fischer_eq_sum (support_add (p := p) (q := p')),
    fischer_eq_sum (Finset.subset_union_left (s₂ := p'.support)),
    fischer_eq_sum (Finset.subset_union_right (s₁ := p.support)), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  ring

theorem fischer_smul_left (c : k) (p q : MvPolynomial σ k) :
    fischer (c • p) q = c * fischer p q := by
  rw [fischer_eq_sum (support_smul (a := c) (f := p)), fischer, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [coeff_smul, smul_eq_mul]
  ring

theorem fischer_add_right (p q q' : MvPolynomial σ k) :
    fischer p (q + q') = fischer p q + fischer p q' := by
  rw [fischer_comm, fischer_add_left, fischer_comm q, fischer_comm q']

theorem fischer_smul_right (c : k) (p q : MvPolynomial σ k) :
    fischer p (c • q) = c * fischer p q := by
  rw [fischer_comm, fischer_smul_left, fischer_comm]

theorem fischer_zero_left (q : MvPolynomial σ k) : fischer 0 q = 0 := by
  simp [fischer]

theorem fischer_zero_right (p : MvPolynomial σ k) : fischer p 0 = 0 := by
  rw [fischer_comm, fischer_zero_left]

theorem fischer_sum_left {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ k)
    (q : MvPolynomial σ k) : fischer (∑ i ∈ s, f i) q = ∑ i ∈ s, fischer (f i) q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fischer_zero_left]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, fischer_add_left, ih]

theorem fischer_sum_right {ι : Type*} (s : Finset ι) (p : MvPolynomial σ k)
    (f : ι → MvPolynomial σ k) : fischer p (∑ i ∈ s, f i) = ∑ i ∈ s, fischer p (f i) := by
  rw [fischer_comm, fischer_sum_left]
  simp only [fischer_comm (f _)]

/-- The Fischer form as a bilinear map. -/
def fischerBilin : MvPolynomial σ k →ₗ[k] MvPolynomial σ k →ₗ[k] k :=
  LinearMap.mk₂ k fischer fischer_add_left fischer_smul_left fischer_add_right fischer_smul_right

@[simp] theorem fischerBilin_apply (p q : MvPolynomial σ k) : fischerBilin p q = fischer p q :=
  rfl

theorem fischer_monomial_left (β : σ →₀ ℕ) (c : k) (q : MvPolynomial σ k) :
    fischer (monomial β c) q = c * q.coeff β * (mfact β : k) := by
  classical
  rw [fischer_eq_sum (support_monomial_subset (s := β) (a := c)), Finset.sum_singleton,
    coeff_monomial]
  simp

/-- Multiplication by `x_v` is adjoint to `∂/∂x_v` for the Fischer form. -/
theorem fischer_X_mul (v : σ) (p q : MvPolynomial σ k) :
    fischer (X v * p) q = fischer p (pderiv v q) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p p' hp hp' => rw [mul_add, fischer_add_left, fischer_add_left, hp, hp']
  | monomial β c =>
    rw [MvPolynomial.X, monomial_mul_monomial, one_mul, fischer_monomial_left,
      fischer_monomial_left, coeff_pderiv, add_comm (Finsupp.single v 1) β, mfact_add_single]
    push_cast
    ring

theorem fischer_pderiv (v : σ) (p q : MvPolynomial σ k) :
    fischer (pderiv v p) q = fischer p (X v * q) := by
  rw [fischer_comm, ← fischer_X_mul, fischer_comm]

/-- Coefficient change commutes with the Fischer form. -/
theorem fischer_map {T : Type*} [CommRing T] (φ : k →+* T) (p q : MvPolynomial σ k) :
    fischer (map φ p) (map φ q) = φ (fischer p q) := by
  rw [fischer_eq_sum (s := p.support) (support_map_subset φ p), fischer]
  simp [map_sum, coeff_map]

end General

section Ordered

variable {σ : Type*} [Fintype σ] {k : Type*} [CommRing k] [LinearOrder k] [IsStrictOrderedRing k]

theorem fischer_self_nonneg (p : MvPolynomial σ k) : 0 ≤ fischer p p :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (mul_self_nonneg _) (Nat.cast_nonneg _)

/-- Over an ordered field the Fischer form is positive definite. -/
theorem eq_zero_of_fischer_self (p : MvPolynomial σ k) (h : fischer p p = 0) : p = 0 := by
  rw [fischer, Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
    mul_nonneg (mul_self_nonneg _) (Nat.cast_nonneg _)] at h
  by_contra hp
  obtain ⟨α, hα⟩ := ne_zero_iff.mp hp
  have h1 := h α (mem_support_iff.mpr hα)
  have h2 : (0 : k) < (mfact α : k) := by exact_mod_cast mfact_pos α
  have h3 : 0 < p.coeff α * p.coeff α := mul_self_pos.mpr hα
  have : 0 < p.coeff α * p.coeff α * (mfact α : k) := mul_pos h3 h2
  linarith

end Ordered

section Derivation

variable {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ} {k : Type*} [CommRing k]

/-- **Contravariance.** For the Fischer form, `D_Z` is adjoint to `D_{Zᵀ}`, where
`(Zᵀ)_i = (Z_i)ᵀ`. -/
theorem fischer_der (Z : I → Matrix (Fin n) (Fin n) k) (p q : MvPolynomial (Var I n) k) :
    fischer (der Z p) q = fischer p (der (fun i => (Z i).transpose) q) := by
  rw [der_apply, der_apply]
  simp only [fischer_sum_left, fischer_sum_right, fischer_smul_left, fischer_smul_right,
    fischer_X_mul, fischer_pderiv, Matrix.transpose_apply]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm]

end Derivation

end Langlands.Representation.GLHighestWeight
