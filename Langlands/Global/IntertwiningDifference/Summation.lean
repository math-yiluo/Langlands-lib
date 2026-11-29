import Langlands.Global.AdelicIntertwiningWeakContinuationReduction

/-! # Translation polynomials and sums of left translates -/

noncomputable section

open Polynomial

set_option autoImplicit false

namespace Langlands.Global

variable {Γ : Type*} [Group Γ]

/-- If `I` is left invariant under a subgroup `V`, conjugation by `m` and by `t` carries `V` into
itself, and `m` commutes with `t`, then `I(m v tᵏ z) = I(tᵏ m v z)` for `v ∈ V`. -/
theorem apply_mul_pow_mul_eq_of_leftInvariant {I : Γ → ℂ} {V : Subgroup Γ}
    (hI : ∀ v ∈ V, ∀ z, I (v * z) = I z) {m t v : Γ} (hv : v ∈ V)
    (hm : ∀ x ∈ V, m * x * m⁻¹ ∈ V) (ht : ∀ x ∈ V, t * x * t⁻¹ ∈ V) (hmt : m * t = t * m)
    (k : ℕ) (z : Γ) :
    I (m * v * t ^ k * z) = I (t ^ k * (m * v) * z) := by
  have htk : ∀ n : ℕ, ∀ x ∈ V, t ^ n * x * (t ^ n)⁻¹ ∈ V := by
    intro n
    induction n with
    | zero => intro x hx; simpa using hx
    | succ n ih =>
      intro x hx
      have h := ih _ (ht x hx)
      rw [pow_succ]
      simpa [mul_assoc] using h
  have hmtk : m * t ^ k = t ^ k * m := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc, hmt, ← mul_assoc, ← pow_succ]
  have h₁ : I (m * v * t ^ k * z) = I (m * t ^ k * z) := by
    rw [show m * v * t ^ k * z = (m * v * m⁻¹) * (m * t ^ k * z) by group]
    exact hI _ (hm v hv) _
  have h₂ : I (t ^ k * (m * v) * z) = I (m * t ^ k * z) := by
    have hx : m * (t ^ k * v * (t ^ k)⁻¹) * m⁻¹ ∈ V := hm _ (htk k v hv)
    rw [show t ^ k * (m * v) * z = (m * (t ^ k * v * (t ^ k)⁻¹) * m⁻¹) * (m * t ^ k * z) by
      rw [← mul_assoc (t ^ k) m, ← hmtk]; group]
    exact hI _ hx _
  rw [h₁, h₂]

/-- A translation polynomial annihilating `I` annihilates every sum
`g ↦ ∑' c, I (γ c * g)`, summable at every `g`, of left translates of `I` by points `γ c` that
pass through the powers of `t` in the sense `I(γ c tᵏ z) = I(tᵏ γ c z)`. -/
theorem aeval_leftTranslationEnd_tsum_eq_zero {ι : Type*} (t : Γ) (D : ℂ[X]) {I : Γ → ℂ}
    (hD : aeval (leftTranslationEnd t) D I = 0) (γ : ι → Γ)
    (hγ : ∀ c k z, I (γ c * t ^ k * z) = I (t ^ k * γ c * z))
    (hs : ∀ g, Summable fun c => I (γ c * g)) :
    aeval (leftTranslationEnd t) D (fun g => ∑' c, I (γ c * g)) = 0 := by
  funext y
  rw [aeval_leftTranslationEnd_apply t D (Nat.lt_succ_self _), Pi.zero_apply]
  have hsum : ∀ k ∈ Finset.range (D.natDegree + 1),
      Summable fun c => D.coeff k * I (γ c * (t ^ k * y)) :=
    fun k _ => (hs _).mul_left _
  simp_rw [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum hsum]
  have hz : ∀ c, ∑ k ∈ Finset.range (D.natDegree + 1), D.coeff k * I (γ c * (t ^ k * y)) = 0 := by
    intro c
    have h := congrFun hD (γ c * y)
    rw [aeval_leftTranslationEnd_apply t D (Nat.lt_succ_self _), Pi.zero_apply] at h
    rw [← h]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_assoc, hγ, mul_assoc]
  simp [hz]

end Langlands.Global
