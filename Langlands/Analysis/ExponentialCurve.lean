import Langlands.Analysis.OperatorExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Complex.Exponential

/-!
# The derivative of the exponential along a curve in a Banach algebra

Let `𝔸` be a complete normed real algebra and `j : L →L[ℝ] 𝔸` a continuous linear map from a
finite-dimensional real normed space with a bracket `br` that `j` carries to the commutator.
The left multiplications `mulOp j Z = (j Z * ·)` satisfy the uniform factorial bound of
`Langlands.Analysis.OperatorExponential` for every growth constant (`factorialBound_mulOp`),
and their exponential series at `1` is the exponential of `𝔸` (`opExp_mulOp`). The derivative
formula `hasDerivAt_opExp_comp` therefore computes the derivative of `s ↦ exp (j (μ s))` along a
curve `μ` in `L`; comparing with the derivative of `s ↦ a exp (s j Y)` identifies the
correction term: if `exp (j (μ s)) = a exp (s j Y)` near `t` and `j` is injective, then
`psi (br(·, μ t)) (μ' t) = Y` (`psi_eq_of_exp_eq`).
-/

noncomputable section

set_option autoImplicit false

open scoped Nat Topology
open NormedSpace Filter

namespace Langlands.Analysis

namespace OperatorExp

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
  {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]

/-- The left multiplications `a ↦ j Z * a`. -/
def mulOp (j : L →L[ℝ] 𝔸) : L →ₗ[ℝ] Module.End ℝ 𝔸 :=
  (LinearMap.mul ℝ 𝔸).comp j.toLinearMap

theorem mulOp_apply (j : L →L[ℝ] 𝔸) (Z : L) (a : 𝔸) : mulOp j Z a = j Z * a := rfl

theorem mulOp_pow_apply (j : L →L[ℝ] 𝔸) (Z : L) (n : ℕ) (a : 𝔸) :
    (mulOp j Z ^ n) a = j Z ^ n * a := by
  induction n generalizing a with
  | zero => simp
  | succ n ih => rw [pow_succ, Module.End.mul_apply, ih, mulOp_apply, pow_succ, mul_assoc]

theorem norm_word_mulOp_le (j : L →L[ℝ] 𝔸) {n : ℕ} (Z : Fin n → L) (a : 𝔸) :
    ‖word (mulOp j) Z a‖ ≤ ‖j‖ ^ n * (∏ i, ‖Z i‖) * ‖a‖ := by
  induction n generalizing a with
  | zero => simp [word]
  | succ n ih =>
    rw [word_succ, Module.End.mul_apply, mulOp_apply, Fin.prod_univ_succ, pow_succ]
    calc ‖j (Z 0) * word (mulOp j) (Fin.tail Z) a‖
        ≤ ‖j (Z 0)‖ * ‖word (mulOp j) (Fin.tail Z) a‖ := norm_mul_le _ _
      _ ≤ (‖j‖ * ‖Z 0‖) * (‖j‖ ^ n * (∏ i, ‖Fin.tail Z i‖) * ‖a‖) :=
          mul_le_mul (j.le_opNorm _) (ih _ a) (norm_nonneg _)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = ‖j‖ ^ n * ‖j‖ * (‖Z 0‖ * ∏ i : Fin n, ‖Z i.succ‖) * ‖a‖ := by
          simp only [Fin.tail]
          ring

/-- The left multiplications satisfy the factorial bound for every growth constant. -/
theorem factorialBound_mulOp (j : L →L[ℝ] 𝔸) {R : ℝ} (hR : 0 < R) :
    FactorialBound (LinearMap.id : 𝔸 →ₗ[ℝ] 𝔸) (mulOp j) R := by
  intro a
  refine ⟨‖a‖ * Real.exp (‖j‖ / R), fun n Z => ?_⟩
  have hfac : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
  have h1 : ‖j‖ ^ n ≤ Real.exp (‖j‖ / R) * R ^ n * n ! := by
    have := Real.pow_div_factorial_le_exp _ (div_nonneg (norm_nonneg j) hR.le) n
    rw [div_pow, div_div, div_le_iff₀ (by positivity)] at this
    linarith
  have hP : 0 ≤ ∏ i, ‖Z i‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  calc ‖(LinearMap.id : 𝔸 →ₗ[ℝ] 𝔸) (word (mulOp j) Z a)‖
      ≤ ‖j‖ ^ n * (∏ i, ‖Z i‖) * ‖a‖ := norm_word_mulOp_le j Z a
    _ ≤ (Real.exp (‖j‖ / R) * R ^ n * n !) * (∏ i, ‖Z i‖) * ‖a‖ := by gcongr
    _ = ‖a‖ * Real.exp (‖j‖ / R) * R ^ n * n ! * ∏ i, ‖Z i‖ := by ring

/-- The exponential series of the left multiplications is the exponential of `𝔸`. -/
theorem opExp_mulOp [CompleteSpace 𝔸] (j : L →L[ℝ] 𝔸) (Z : L) (a : 𝔸) :
    opExp (LinearMap.id : 𝔸 →ₗ[ℝ] 𝔸) (mulOp j) Z a = exp (j Z) * a := by
  rw [exp_eq_tsum (𝕂 := ℝ)]
  simp only [opExp, LinearMap.id_apply, mulOp_pow_apply]
  rw [← (expSeries_summable' (𝕂 := ℝ) (j Z)).tsum_mul_right]
  simp only [smul_mul_assoc]

/-- **The correction term of a curve of exponentials.** If `j` is injective, carries `br` to the
commutator, and `exp (j (μ s)) = a * exp (s • j Y)` for `s` near `t`, then
`psi (br(·, μ t)) (μ' t) = Y`. -/
theorem psi_eq_of_exp_eq [CompleteSpace 𝔸] [FiniteDimensional ℝ L] (j : L →L[ℝ] 𝔸) (hj : Function.Injective j)
    (br : L →ₗ[ℝ] L →ₗ[ℝ] L) (hbr : ∀ X Y, j (br X Y) = j X * j Y - j Y * j X)
    {μ : ℝ → L} {μ' : L} {t : ℝ} (hμ : HasDerivAt μ μ' t) {a : 𝔸} {Y : L}
    (heq : ∀ᶠ s in 𝓝 t, exp (j (μ s)) = a * exp (s • j Y)) :
    psi (LinearMap.toContinuousLinearMap (br.flip (μ t))) μ' = Y := by
  set R : ℝ := 1 / (‖μ t‖ + 1) with hRdef
  have hR : 0 < R := by positivity
  have hRμ : R * ‖μ t‖ < 1 := by
    rw [hRdef, one_div, inv_mul_lt_one₀ (by positivity)]
    linarith
  set θ : L →L[ℝ] L := LinearMap.toContinuousLinearMap (br.flip (μ t))
  have hθ : ∀ X, mulOp j (θ X) = mulOp j X * mulOp j (μ t) - mulOp j (μ t) * mulOp j X := by
    intro X
    ext b
    simp only [θ, LinearMap.coe_toContinuousLinearMap', LinearMap.flip_apply, mulOp_apply,
      Module.End.mul_apply, LinearMap.sub_apply, hbr, sub_mul, mul_assoc]
  have h := hasDerivAt_opExp_comp hR (factorialBound_mulOp j hR) 1 hμ hRμ θ hθ
  simp only [opExp_mulOp, mulOp_apply, mul_one] at h
  have h2 : HasDerivAt (fun s : ℝ => a * exp (s • j Y)) (a * (exp (t • j Y) * j Y)) t :=
    (hasDerivAt_exp_smul_const (𝕂 := ℝ) (j Y) t).const_mul a
  have h3 := h.unique (h2.congr_of_eventuallyEq heq)
  rw [← mul_assoc, ← heq.self_of_nhds] at h3
  have hu : IsUnit (exp (j (μ t))) :=
    isUnit_exp_of_mem_ball (𝕂 := ℝ) (by rw [expSeries_radius_eq_top]; exact edist_lt_top _ _)
  exact hj (hu.mul_left_cancel h3)

end OperatorExp

end Langlands.Analysis
