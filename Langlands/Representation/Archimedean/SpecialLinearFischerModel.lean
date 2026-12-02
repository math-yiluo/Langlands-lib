import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Basic.Complex.BigOperators

/-!
# The polynomial model of `𝔤𝔩_n(ℂ)` and the Fischer inner product

On the polynomial ring `ℂ[x_{jk}]` in the entries of an `n × n` matrix of variables, a matrix
`X` acts by the derivation `D_X` with `D_X(x_{jk}) = Σ_l X_{lj} x_{lk}`, that is
`D_X = Σ_{i,j,k} X_{ij} x_{ik} ∂/∂x_{jk}`, and `X ↦ D_X` is a Lie algebra homomorphism. The
Fischer inner product `⟨p, q⟩ = Σ_α conj(p_α) q_α α!` makes multiplication by `x_v` adjoint to
`∂/∂x_v`, hence `D_X` adjoint to `D_{Xᴴ}`; so every `X` with `Xᴴ = -X` acts by a skew-Hermitian
operator. The derivations `D_X` preserve the homogeneous components.
-/

noncomputable section

open MvPolynomial

open scoped Matrix

set_option autoImplicit false

namespace Langlands.Archimedean.SpecialLinearFischer

variable {n : ℕ}

/-- Polynomials in the entries `x_{jk}` of an `n × n` matrix of variables. -/
abbrev Poly (n : ℕ) := MvPolynomial (Fin n × Fin n) ℂ

/-- The derivation `D_X` of `ℂ[x_{jk}]` with `D_X(x_{jk}) = Σ_l X_{lj} x_{lk}`. -/
def der (X : Matrix (Fin n) (Fin n) ℂ) : Derivation ℂ (Poly n) (Poly n) :=
  mkDerivation ℂ fun v => ∑ l, X l v.1 • (MvPolynomial.X (l, v.2) : Poly n)

theorem der_X (X : Matrix (Fin n) (Fin n) ℂ) (v : Fin n × Fin n) :
    der X (MvPolynomial.X v) = ∑ l, X l v.1 • (MvPolynomial.X (l, v.2) : Poly n) :=
  mkDerivation_X _ _ _

theorem derivation_sum_apply {ι : Type*} (s : Finset ι) (f : ι → Derivation ℂ (Poly n) (Poly n))
    (a : Poly n) : (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  have := map_sum (Derivation.coeFnAddMonoidHom (R := ℂ) (A := Poly n) (M := Poly n)) f s
  simp only [Derivation.coeFnAddMonoidHom_apply] at this
  rw [this, Finset.sum_apply]

/-- `D_X = Σ_{i,j,k} X_{ij} x_{ik} ∂/∂x_{jk}`. -/
theorem der_eq_sum (X : Matrix (Fin n) (Fin n) ℂ) :
    der X = ∑ i, ∑ j, ∑ k, X i j • (MvPolynomial.X (i, k) : Poly n) • pderiv (j, k) := by
  apply derivation_ext
  intro v
  rw [der_X]
  simp only [derivation_sum_apply, Derivation.smul_apply, pderiv_X,
    Pi.single_apply, smul_eq_mul]
  rw [Finset.sum_congr rfl fun i _ => (Finset.sum_eq_single v.1 ?_ ?_)]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single v.2]
    · simp
    · intro k _ hk
      have : v ≠ (v.1, k) := fun h => hk (by rw [h])
      simp [this]
    · simp
  · intro j _ hj
    refine Finset.sum_eq_zero fun k _ => ?_
    have : v ≠ (j, k) := fun h => hj (by rw [h])
    simp [this]
  · simp

theorem der_apply (X : Matrix (Fin n) (Fin n) ℂ) (p : Poly n) :
    der X p = ∑ i, ∑ j, ∑ k, X i j • (MvPolynomial.X (i, k) * pderiv (j, k) p) := by
  conv_lhs => rw [der_eq_sum]
  simp [Derivation.smul_apply, smul_eq_mul]

theorem der_add (X Y : Matrix (Fin n) (Fin n) ℂ) : der (X + Y) = der X + der Y := by
  apply derivation_ext
  intro v
  simp [der_X, add_smul, Finset.sum_add_distrib]

theorem der_smul (c : ℂ) (X : Matrix (Fin n) (Fin n) ℂ) : der (c • X) = c • der X := by
  apply derivation_ext
  intro v
  simp [der_X, Finset.smul_sum, smul_smul]

/-- `X ↦ D_X` as a `ℂ`-linear map. -/
def derLin : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Derivation ℂ (Poly n) (Poly n) where
  toFun := der
  map_add' := der_add
  map_smul' := der_smul

theorem derLin_apply (X : Matrix (Fin n) (Fin n) ℂ) : derLin X = der X := rfl

theorem der_sub (X Y : Matrix (Fin n) (Fin n) ℂ) : der (X - Y) = der X - der Y :=
  map_sub derLin X Y

theorem der_zero : der (0 : Matrix (Fin n) (Fin n) ℂ) = 0 :=
  map_zero derLin

/-- `X ↦ D_X` is a Lie algebra homomorphism: `D_{XY - YX} = [D_X, D_Y]`. -/
theorem der_commutator (X Y : Matrix (Fin n) (Fin n) ℂ) :
    der (X * Y - Y * X) = ⁅der X, der Y⁆ := by
  apply derivation_ext
  intro v
  simp only [Derivation.commutator_apply, der_X, map_sum, Derivation.map_smul,
    Matrix.sub_apply, Matrix.mul_apply, sub_smul, Finset.sum_sub_distrib, Finset.smul_sum,
    smul_smul, Finset.sum_smul]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
    ring_nf
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
    ring_nf


/-! ### The Fischer inner product -/

/-- The multi-factorial `α! = ∏_v (α v)!` of an exponent vector `α`. -/
def mfact (α : (Fin n × Fin n) →₀ ℕ) : ℕ := ∏ v, (α v).factorial

theorem mfact_pos (α : (Fin n × Fin n) →₀ ℕ) : 0 < mfact α :=
  Finset.prod_pos fun _ _ => Nat.factorial_pos _

theorem mfact_add_single (α : (Fin n × Fin n) →₀ ℕ) (v : Fin n × Fin n) :
    mfact (α + Finsupp.single v 1) = (α v + 1) * mfact α := by
  classical
  unfold mfact
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v),
    ← Finset.mul_prod_erase Finset.univ (fun u => (α u).factorial) (Finset.mem_univ v)]
  have : ∏ u ∈ Finset.univ.erase v, ((α + Finsupp.single v 1 : (Fin n × Fin n) →₀ ℕ) u).factorial
      = ∏ u ∈ Finset.univ.erase v, (α u).factorial := by
    refine Finset.prod_congr rfl fun u hu => ?_
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hu), add_zero]
  rw [this, Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ, mul_assoc]

/-- The Fischer inner product `⟨p, q⟩ = Σ_α conj(p_α) q_α α!` on `ℂ[x_{jk}]`. -/
def fischer (p q : Poly n) : ℂ :=
  ∑ α ∈ p.support, star (p.coeff α) * q.coeff α * (mfact α : ℂ)

theorem fischer_eq_sum {p q : Poly n} {s : Finset ((Fin n × Fin n) →₀ ℕ)}
    (hs : p.support ⊆ s) :
    fischer p q = ∑ α ∈ s, star (p.coeff α) * q.coeff α * (mfact α : ℂ) := by
  unfold fischer
  refine Finset.sum_subset hs fun α _ hα => ?_
  rw [notMem_support_iff.mp hα]
  simp

theorem fischer_eq_sum' {p q : Poly n} {s : Finset ((Fin n × Fin n) →₀ ℕ)}
    (hs : q.support ⊆ s) :
    fischer p q = ∑ α ∈ s, star (p.coeff α) * q.coeff α * (mfact α : ℂ) := by
  classical
  rw [fischer_eq_sum (Finset.subset_union_left (s₂ := s))]
  symm
  refine Finset.sum_subset Finset.subset_union_right fun α _ hα => ?_
  rw [notMem_support_iff.mp fun h => hα (hs h)]
  simp

theorem fischer_add_left (p p' q : Poly n) :
    fischer (p + p') q = fischer p q + fischer p' q := by
  classical
  rw [fischer_eq_sum (support_add (p := p) (q := p')),
    fischer_eq_sum (Finset.subset_union_left (s₂ := p'.support)),
    fischer_eq_sum (Finset.subset_union_right (s₁ := p.support)), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, star_add]
  ring

theorem fischer_smul_left (c : ℂ) (p q : Poly n) :
    fischer (c • p) q = star c * fischer p q := by
  rw [fischer_eq_sum (support_smul (a := c) (f := p)), fischer, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [coeff_smul, smul_eq_mul, star_mul']
  ring

theorem fischer_add_right (p q q' : Poly n) :
    fischer p (q + q') = fischer p q + fischer p q' := by
  unfold fischer
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  ring

theorem fischer_smul_right (c : ℂ) (p q : Poly n) :
    fischer p (c • q) = c * fischer p q := by
  unfold fischer
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [coeff_smul, smul_eq_mul]
  ring

theorem fischer_zero_left (q : Poly n) : fischer 0 q = 0 := by
  simp [fischer]

theorem fischer_zero_right (p : Poly n) : fischer p 0 = 0 := by
  simp [fischer]

theorem fischer_sum_left {ι : Type*} (s : Finset ι) (f : ι → Poly n) (q : Poly n) :
    fischer (∑ i ∈ s, f i) q = ∑ i ∈ s, fischer (f i) q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fischer_zero_left]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, fischer_add_left, ih]

theorem fischer_sum_right {ι : Type*} (s : Finset ι) (p : Poly n) (f : ι → Poly n) :
    fischer p (∑ i ∈ s, f i) = ∑ i ∈ s, fischer p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fischer_zero_right]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, fischer_add_right, ih]

theorem star_fischer (p q : Poly n) : star (fischer q p) = fischer p q := by
  classical
  rw [fischer_eq_sum (Finset.subset_union_right (s₁ := p.support)),
    fischer_eq_sum (Finset.subset_union_left (s₂ := q.support)), star_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [star_mul', star_star, star_natCast]
  ring

theorem fischer_self (p : Poly n) :
    fischer p p = ((∑ α ∈ p.support, Complex.normSq (p.coeff α) * (mfact α : ℝ) : ℝ) : ℂ) := by
  unfold fischer
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self, Complex.ofReal_natCast]
  rfl

theorem fischer_self_nonneg (p : Poly n) :
    0 ≤ ∑ α ∈ p.support, Complex.normSq (p.coeff α) * (mfact α : ℝ) :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Complex.normSq_nonneg _) (Nat.cast_nonneg _)

theorem eq_zero_of_fischer_self (p : Poly n) (h : fischer p p = 0) : p = 0 := by
  rw [fischer_self, Complex.ofReal_eq_zero, Finset.sum_eq_zero_iff_of_nonneg fun α _ =>
    mul_nonneg (Complex.normSq_nonneg _) (Nat.cast_nonneg _)] at h
  ext α
  by_contra hα
  have h1 := h α (mem_support_iff.mpr hα)
  have h2 : (0 : ℝ) < (mfact α : ℝ) := by exact_mod_cast mfact_pos α
  have h3 : 0 < Complex.normSq (p.coeff α) := Complex.normSq_pos.mpr hα
  have : 0 < Complex.normSq (p.coeff α) * (mfact α : ℝ) := mul_pos h3 h2
  linarith

theorem fischer_monomial_left (β : (Fin n × Fin n) →₀ ℕ) (c : ℂ) (q : Poly n) :
    fischer (monomial β c) q = star c * q.coeff β * (mfact β : ℂ) := by
  classical
  rw [fischer_eq_sum (support_monomial_subset (s := β) (a := c)), Finset.sum_singleton,
    coeff_monomial]
  simp

/-- Multiplication by `x_v` is adjoint to `∂/∂x_v` for the Fischer inner product. -/
theorem fischer_X_mul (v : Fin n × Fin n) (p q : Poly n) :
    fischer (MvPolynomial.X v * p) q = fischer p (pderiv v q) := by
  induction p using MvPolynomial.induction_on' with
  | add p p' hp hp' => rw [mul_add, fischer_add_left, fischer_add_left, hp, hp']
  | monomial β c =>
    rw [MvPolynomial.X, monomial_mul_monomial, one_mul, fischer_monomial_left,
      fischer_monomial_left, coeff_pderiv, add_comm (Finsupp.single v 1) β,
      mfact_add_single]
    push_cast
    ring

theorem fischer_pderiv (v : Fin n × Fin n) (p q : Poly n) :
    fischer (pderiv v p) q = fischer p (MvPolynomial.X v * q) := by
  rw [← star_fischer, ← fischer_X_mul, star_fischer]

/-- **Contravariance.** For the Fischer inner product, `D_X` is adjoint to `D_{Xᴴ}`. -/
theorem fischer_der (X : Matrix (Fin n) (Fin n) ℂ) (p q : Poly n) :
    fischer (der X p) q = fischer p (der Xᴴ q) := by
  rw [der_apply, der_apply]
  simp only [fischer_sum_left, fischer_sum_right, fischer_smul_left, fischer_smul_right,
    fischer_X_mul, fischer_pderiv, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]

/-- Every `X` with `Xᴴ = -X` acts by a skew-Hermitian operator for the Fischer product. -/
theorem fischer_der_skew (X : Matrix (Fin n) (Fin n) ℂ) (hX : Xᴴ = -X) (p q : Poly n) :
    fischer (der X p) q + fischer p (der X q) = 0 := by
  rw [fischer_der, hX, show -X = (-1 : ℂ) • X by simp, der_smul, Derivation.smul_apply,
    fischer_smul_right]
  ring

/-! ### Homogeneous components -/

theorem der_isHomogeneous (X : Matrix (Fin n) (Fin n) ℂ) {d : ℕ} {p : Poly n}
    (hp : p.IsHomogeneous d) : (der X p).IsHomogeneous d := by
  rw [← mem_homogeneousSubmodule, der_apply]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_
  rw [mem_homogeneousSubmodule]
  obtain _ | d := d
  · rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hp
    rw [hp, pderiv_C, mul_zero]
    exact isHomogeneous_zero _ _ _
  · simpa [add_comm] using (isHomogeneous_X ℂ (i, k)).mul (hp.pderiv (i := (j, k)))

end Langlands.Archimedean.SpecialLinearFischer
