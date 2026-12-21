import Langlands.Endoscopy.Generic.Semisimple
import Langlands.Group.PositivePowerPolynomial

/-! # Zariski closure of the powers of a diagonalizable matrix -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.Data.StandardOutKernel

open Matrix MvPolynomial

/-- A polynomial in the entries of `Q * diagonal d * R` is a polynomial in `d`. -/
private theorem exists_poly_conj_diagonal {n : ℕ} (p : MvPolynomial (Fin n × Fin n) ℂ)
    (Q R : Matrix (Fin n) (Fin n) ℂ) :
    ∃ q : MvPolynomial (Fin n) ℂ, ∀ d : Fin n → ℂ,
      eval (fun ij => (Q * diagonal d * R) ij.1 ij.2) p = eval d q := by
  let g : Fin n × Fin n → MvPolynomial (Fin n) ℂ := fun ij => ∑ l, C (Q ij.1 l * R l ij.2) * X l
  refine ⟨bind₁ g p, fun d => ?_⟩
  have h1 : eval d (bind₁ g p) = eval (fun ij => eval d (g ij)) p :=
    eval₂Hom_bind₁ (RingHom.id ℂ) d g p
  rw [h1]
  refine congrArg (fun x => eval x p) (funext fun ij => ?_)
  rw [Matrix.mul_apply]
  simp only [g, map_sum, map_mul, eval_C, eval_X, Matrix.mul_diagonal]
  exact Finset.sum_congr rfl fun l _ => by ring

/-- Let `p` be a polynomial in the matrix entries vanishing at `Q * diagonal (λ ^ k) * R` for every
natural number `k`. If every multiplicative relation `∏ λᵢ ^ αᵢ = ∏ λᵢ ^ βᵢ` (with natural
exponents) between the entries of `λ` also holds between the entries of `μ`, then `p` vanishes at
`Q * diagonal μ * R`. -/
theorem eval_conj_diagonal_eq_zero {n : ℕ} (p : MvPolynomial (Fin n × Fin n) ℂ)
    (Q R : Matrix (Fin n) (Fin n) ℂ) (lam mu : Fin n → ℂ)
    (hrel : ∀ α β : Fin n → ℕ, ∏ i, lam i ^ α i = ∏ i, lam i ^ β i →
      ∏ i, mu i ^ α i = ∏ i, mu i ^ β i)
    (h : ∀ k : ℕ, eval (fun ij => (Q * diagonal (lam ^ k) * R) ij.1 ij.2) p = 0) :
    eval (fun ij => (Q * diagonal mu * R) ij.1 ij.2) p = 0 := by
  classical
  obtain ⟨q, hq⟩ := exists_poly_conj_diagonal p Q R
  rw [hq]
  simp only [hq] at h
  let b : (Fin n →₀ ℕ) → ℂ := fun α => ∏ i, lam i ^ α i
  have hmom : ∀ m : ℕ, ∑ α ∈ q.support, q.coeff α * b α ^ m = 0 := by
    intro m
    have := h m
    rw [eval_eq'] at this
    rw [← this]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp only [b, Pi.pow_apply, ← Finset.prod_pow, ← pow_mul, mul_comm m]
  let f : ℂ → ℂ := fun z => ∏ i, mu i ^ (Classical.epsilon fun α : Fin n →₀ ℕ => b α = z) i
  have hf : ∀ α : Fin n →₀ ℕ, f (b α) = ∏ i, mu i ^ α i := fun α =>
    hrel _ _ (Classical.epsilon_spec (p := fun β : Fin n →₀ ℕ => b β = b α) ⟨α, rfl⟩)
  have := Langlands.Group.PositivePowerPolynomial.sum_mul_apply_eq_zero_of_moments
    q.support (fun α => q.coeff α) b hmom f
  rw [eval_eq', ← this]
  exact Finset.sum_congr rfl fun α _ => by rw [hf]

/-- The `k`-th power of `Q * diagonal λ * Q⁻¹` is `Q * diagonal (λ ^ k) * Q⁻¹`. -/
theorem conj_diagonal_pow {n : ℕ} (Q : Matrix.GeneralLinearGroup (Fin n) ℂ) (lam : Fin n → ℂ)
    (k : ℕ) :
    (Q.val * diagonal lam * Q⁻¹.val) ^ k = Q.val * diagonal (lam ^ k) * Q⁻¹.val := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, ← diagonal_pow, ← diagonal_pow, pow_succ]
    calc Q.val * diagonal lam ^ k * Q⁻¹.val * (Q.val * diagonal lam * Q⁻¹.val)
        = Q.val * diagonal lam ^ k * (Q⁻¹.val * Q.val) * diagonal lam * Q⁻¹.val := by
          simp only [Matrix.mul_assoc]
      _ = Q.val * (diagonal lam ^ k * diagonal lam) * Q⁻¹.val := by
          rw [Units.inv_mul, Matrix.mul_one, Matrix.mul_assoc Q.val]

/-- For an algebraic matrix model, if `Q * diagonal λ * Q⁻¹` lies in `Ĝ` and every multiplicative
relation between the entries of `λ` holds between the entries of `μ`, then `Q * diagonal μ * Q⁻¹`
lies in `Ĝ`. -/
theorem conj_diagonal_mem {W : Type*} [Group W] {L : Generic.MatrixLGroup W}
    (hL : L.Algebraic) {s : Parameter.ComplexGL L.n} (hs : s ∈ L.dual)
    (Q : Parameter.ComplexGL L.n) {lam mu : Fin L.n → ℂ}
    (hsQ : s.val = Q.val * diagonal lam * Q⁻¹.val)
    (hrel : ∀ α β : Fin L.n → ℕ, ∏ i, lam i ^ α i = ∏ i, lam i ^ β i →
      ∏ i, mu i ^ α i = ∏ i, mu i ^ β i)
    {x : Parameter.ComplexGL L.n} (hx : x.val = Q.val * diagonal mu * Q⁻¹.val) :
    x ∈ L.dual := by
  refine hL x fun p hp => ?_
  rw [hx]
  refine eval_conj_diagonal_eq_zero p Q.val Q⁻¹.val lam mu hrel fun k => ?_
  have := hp (s ^ k) (L.dual.pow_mem hs k)
  rwa [Units.val_pow_eq_pow_val, hsQ, conj_diagonal_pow] at this

end Langlands.Endoscopy.Data.StandardOutKernel
