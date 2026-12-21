import Langlands.Covering.KazhdanPatterson.KPTraceRealPolar
import Langlands.Covering.KazhdanPatterson.KPTraceRealRadialPair
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! # Smooth real polar decomposition on invertible matrices -/

noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson.KPArchRadial
open Matrix Filter
open scoped Matrix.Norms.Operator MatrixOrder ContDiff
variable {m : ℕ}
local notation "M" => Matrix (Fin m) (Fin m) ℝ

/-- The derivative of matrix squaring at the positive polar factor. -/
def polarSquareDerivative (P : M) : M →ₗ[ℝ] M :=
  LinearMap.mulLeft ℝ P + LinearMap.mulRight ℝ P

private theorem diagonalize_posDef {P : M} (hp : P.PosDef) :
    ∃ (R : M) (u : Fin m → ℝ), Rᵀ * R = 1 ∧ (∀ i, 0 < u i) ∧ P * R = R * diagonal u := by
  obtain ⟨x,hx,hs⟩ := exists_pos_singularSquares (complexifyRealGL hp.isUnit.unit).isUnit
  let u := fun i => Real.sqrt (x i)
  have hu : ∀ i, 0 < u i := fun i => Real.sqrt_pos.mpr (hx i)
  have he : u ^ 2 = x := funext fun i => Real.sq_sqrt (hx i).le
  obtain ⟨L,R,h⟩ := exists_realSingularFrames (H := P) hu (he.symm ▸ hs)
  have hL : L = R := by
    have h1 := h.polar.symm.trans (realPolar_posDef hp)
    rw [← Matrix.mul_one L, ← h.right, ← Matrix.mul_assoc, h1, Matrix.one_mul]
  exact ⟨R,u,h.right,hu,by rw [h.mul,hL]⟩

theorem polarSquareDerivative_bijective {P : M} (hp : P.PosDef) :
    Function.Bijective (polarSquareDerivative P) := by
  suffices hi : Function.Injective (polarSquareDerivative P) from
    ⟨hi,LinearMap.surjective_of_injective hi⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro X hX
  change P * X + X * P = 0 at hX
  obtain ⟨R,u,hR,hu,hr⟩ := diagonalize_posDef hp
  have hr' : Rᵀ * P = diagonal u * Rᵀ := by
    have ht : Pᵀ = P := hp.isHermitian.eq
    simpa only [transpose_mul, ht, diagonal_transpose] using congrArg Matrix.transpose hr
  have hz : diagonal u * (Rᵀ * X * R) + (Rᵀ * X * R) * diagonal u = 0 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hr', Matrix.mul_assoc Rᵀ P,
      Matrix.mul_assoc _ R (diagonal u), ← hr, ← Matrix.mul_assoc (Rᵀ * X) P,
      Matrix.mul_assoc Rᵀ X P, ← add_mul, ← mul_add, hX, mul_zero, zero_mul]
  have he : Rᵀ * X * R = 0 := by
    ext i j
    have h := congrArg (fun A : M => A i j) hz
    simp only [Matrix.add_apply, diagonal_mul, mul_diagonal, Matrix.zero_apply,
      mul_comm _ (u j), ← add_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (add_pos (hu i) (hu j)).ne'
  have hr₁ := mul_eq_one_comm.mp hR
  rw [← Matrix.one_mul X, ← hr₁, Matrix.mul_assoc, ← Matrix.mul_one (Rᵀ * X), ← hr₁,
    ← Matrix.mul_assoc (Rᵀ * X), he, zero_mul, mul_zero]

theorem contDiffAt_realPolarPositive {H : M} (h : IsUnit H) :
    ContDiffAt ℝ ∞ realPolarPositive H := by
  let P := realPolarPositive H
  let e := (LinearEquiv.ofBijective (polarSquareDerivative P)
    (polarSquareDerivative_bijective (realPolarPositive_posDef h))).toContinuousLinearEquiv
  let f : M → M := fun A => A * A
  have hf : ContDiffAt ℝ ∞ f P := contDiffAt_id.mul contDiffAt_id
  have hd : HasFDerivAt f (e : M →L[ℝ] M) P :=
    (hasFDerivAt_id (𝕜 := ℝ) P).mul' (hasFDerivAt_id P)
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hs (A : M) : f (realPolarPositive A) = Aᵀ * A :=
    CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self A).nonneg
  have hg : ContDiffAt ℝ ∞ (fun A : M => f (realPolarPositive A)) H := by
    simp_rw [hs]
    exact (transposeLinearEquiv (Fin m) (Fin m) ℝ ℝ).toContinuousLinearEquiv.contDiff.contDiffAt.mul
      contDiffAt_id
  apply ((hf.to_localInverse hd hn).comp H hg).congr_of_eventuallyEq
  have hi := (hf.hasStrictFDerivAt' hd hn).eventually_left_inverse
  filter_upwards [continuous_realPolarPositive.continuousAt.eventually hi] with A hA using hA.symm

theorem contDiffAt_realPolar {H : M} (h : IsUnit H) : ContDiffAt ℝ ∞ realPolar H := by
  have hi : ContDiffAt ℝ ∞ (fun P : M => P⁻¹) (realPolarPositive H) := by
    simp only [nonsing_inv_eq_ringInverse]
    exact contDiffAt_ringInverse ℝ (realPolarPositive_posDef h).isUnit.unit
  exact contDiffAt_id.mul (hi.comp H (contDiffAt_realPolarPositive h))

end Langlands.KazhdanPatterson.KPArchRadial
