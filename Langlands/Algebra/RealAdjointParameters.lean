import Langlands.Algebra.FiniteLinearCurve
import Mathlib.Algebra.Lie.AdjointAction.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-! # Real adjoint parameters from exponentials of inner derivations -/

noncomputable section

open NormedSpace
open scoped ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Algebra

attribute [local instance 100] LieRing.ofAssociativeRing

section Normed

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L]

private theorem eq_exp_apply_of_hasDerivAt_real (A : L →L[ℝ] L) (f : ℝ → L)
    (hf : ∀ t, HasDerivAt f (A (f t)) t) (t : ℝ) :
    f t = exp (t • A) (f 0) := by
  let : NormedAlgebra ℚ (L →L[ℝ] L) := NormedAlgebra.restrictScalars ℚ ℝ _
  let E (r : ℝ) : L →L[ℝ] L := exp (r • (-A))
  let g (r : ℝ) : L := E r (f r)
  have hg (r : ℝ) : HasDerivAt g 0 r := by
    have he : HasDerivAt E (E r * (-A)) r := hasDerivAt_exp_smul_const (-A) r
    have h := he.clm_apply (hf r)
    change HasDerivAt g (E r (-A (f r)) + E r (A (f r))) r at h
    rwa [map_neg, neg_add_cancel] at h
  have h := is_const_of_deriv_eq_zero (fun r ↦ (hg r).differentiableAt) (fun r ↦ (hg r).deriv) t 0
  have h0 : g 0 = f 0 := by simp [g, E]
  rw [h0] at h
  have happly := congrArg (fun y ↦ exp (t • A) y) h
  change (exp (t • A) * E t) (f t) = _ at happly
  rw [show E t = exp (-(t • A)) by unfold E; rw [smul_neg],
    ← exp_add_of_commute (Commute.refl (t • A)).neg_right, add_neg_cancel, exp_zero] at happly
  exact happly

end Normed

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]

/-- The norm on a finite-dimensional real Lie algebra induced by its finite basis. -/
abbrev realLieAlgebraNorm (L : Type*) [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] :
    NormedAddCommGroup L :=
  NormedAddCommGroup.induced L (Fin (Module.finrank ℝ L) → ℝ) (Module.finBasis ℝ L).equivFun
    (Module.finBasis ℝ L).equivFun.injective

attribute [local instance] realLieAlgebraNorm

/-- The normed space structure for `realLieAlgebraNorm`. -/
abbrev realLieAlgebraNormedSpace (L : Type*) [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] :
    NormedSpace ℝ L :=
  NormedSpace.induced ℝ L (Fin (Module.finrank ℝ L) → ℝ) (Module.finBasis ℝ L).equivFun

attribute [local instance] realLieAlgebraNormedSpace

private local instance : CompleteSpace L := FiniteDimensional.complete ℝ L

/-- The Lie bracket as a continuous bilinear map on a finite-dimensional real Lie algebra. -/
def continuousRealLieAdjoint : L →L[ℝ] L →L[ℝ] L :=
  (LieAlgebra.ad ℝ L).toLinearMap.toContinuousBilinearMap

@[simp]
theorem continuousRealLieAdjoint_apply (x y : L) :
    continuousRealLieAdjoint x y = ⁅x, y⁆ :=
  rfl

set_option maxHeartbeats 800000 in
/-- The exponential of a scalar multiple of an inner derivation preserves brackets. -/
theorem exp_continuousRealLieAdjoint_map_lie (x y z : L) (t : ℝ) :
    exp (t • continuousRealLieAdjoint x) ⁅y, z⁆ =
      ⁅exp (t • continuousRealLieAdjoint x) y, exp (t • continuousRealLieAdjoint x) z⁆ := by
  let A := continuousRealLieAdjoint x
  let F (r : ℝ) := ⁅exp (r • A) y, exp (r • A) z⁆
  have hg (w : L) (r : ℝ) :
      HasDerivAt (fun s : ℝ ↦ exp (s • A) w) (A (exp (r • A) w)) r :=
    (ContinuousLinearMap.apply ℝ L w).hasFDerivAt.comp_hasDerivAt r (hasDerivAt_exp_smul_const' A r)
  have hF (r : ℝ) : HasDerivAt F (A (F r)) r := by
    have h := (continuousRealLieAdjoint.hasFDerivAt.comp_hasDerivAt r (hg y r)).clm_apply (hg z r)
    change HasDerivAt F
      (⁅⁅x, exp (r • A) y⁆, exp (r • A) z⁆ + ⁅exp (r • A) y, ⁅x, exp (r • A) z⁆⁆) r at h
    rw [← leibniz_lie] at h
    exact h
  have h := eq_exp_apply_of_hasDerivAt_real A F hF t
  have h0 : F 0 = ⁅y, z⁆ := by simp [F, one_apply_eq_self]
  rw [h0] at h
  exact h.symm

/-- The ordered product of the adjoint exponentials of the parameter directions. -/
def adjointParameterProduct : {d : ℕ} → (Fin d → L) → (Fin d → ℝ) → L →L[ℝ] L
  | 0, _, _ => 1
  | d + 1, b, p => exp (p 0 • continuousRealLieAdjoint (b 0)) *
      adjointParameterProduct (fun i : Fin d ↦ b i.succ) (fun i : Fin d ↦ p i.succ)

/-- The parameter of the adjoint field induced by an orbit-coordinate derivative. -/
def adjointParameterDirection : {d : ℕ} → (Fin d → L) → (Fin d → ℝ) → (Fin d → ℝ) → L
  | 0, _, _, _ => 0
  | d + 1, b, p, v => v 0 • b 0 + exp (p 0 • continuousRealLieAdjoint (b 0))
      (adjointParameterDirection (fun i : Fin d ↦ b i.succ) (fun i : Fin d ↦ p i.succ)
        (fun i : Fin d ↦ v i.succ))

private theorem contDiff_exp_endomorphism : ContDiff ℝ ∞ (exp : (L →L[ℝ] L) → L →L[ℝ] L) :=
  contDiff_iff_contDiffAt.mpr fun x ↦ (exp_analytic (𝕂 := ℝ) x).contDiffAt

private def parameterTail (d : ℕ) : (Fin (d + 1) → ℝ) →L[ℝ] Fin d → ℝ :=
  ContinuousLinearMap.pi fun i : Fin d ↦ ContinuousLinearMap.proj i.succ

theorem contDiff_adjointParameterProduct {d : ℕ} (b : Fin d → L) :
    ContDiff ℝ ∞ (adjointParameterProduct b) := by
  induction d with
  | zero => exact contDiff_const
  | succ d ih =>
    let A := continuousRealLieAdjoint (b 0)
    have hp : ContDiff ℝ ∞ (fun p : Fin (d + 1) → ℝ ↦ p 0) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) ↦ ℝ) 0).contDiff
    exact (contDiff_exp_endomorphism.comp (hp.smul (contDiff_const (c := A)))).mul
      ((ih (fun i : Fin d ↦ b i.succ)).comp (parameterTail d).contDiff)

theorem contDiff_adjointParameterDirection {d : ℕ} (b : Fin d → L) (v : Fin d → ℝ) :
    ContDiff ℝ ∞ (fun p ↦ adjointParameterDirection b p v) := by
  induction d with
  | zero => exact contDiff_const
  | succ d ih =>
    let A := continuousRealLieAdjoint (b 0)
    have hp : ContDiff ℝ ∞ (fun p : Fin (d + 1) → ℝ ↦ p 0) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) ↦ ℝ) 0).contDiff
    exact contDiff_const.add ((contDiff_exp_endomorphism.comp
      (hp.smul (contDiff_const (c := A)))).clm_apply
      ((ih (fun i : Fin d ↦ b i.succ) (fun i : Fin d ↦ v i.succ)).comp (parameterTail d).contDiff))

theorem adjointParameterProduct_map_lie {d : ℕ} (b : Fin d → L) (p : Fin d → ℝ) (x y : L) :
    adjointParameterProduct b p ⁅x, y⁆ = ⁅adjointParameterProduct b p x, adjointParameterProduct b p y⁆ := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [adjointParameterProduct]
    simp only [mul_apply_eq_comp, ih,
      exp_continuousRealLieAdjoint_map_lie]

theorem isUnit_adjointParameterProduct {d : ℕ} (b : Fin d → L) (p : Fin d → ℝ) :
    IsUnit (adjointParameterProduct b p) := by
  let : NormedAlgebra ℚ (L →L[ℝ] L) := NormedAlgebra.restrictScalars ℚ ℝ _
  induction d with
  | zero => exact isUnit_one
  | succ d ih => exact (isUnit_exp _).mul (ih _ _)

@[simp]
theorem adjointParameterProduct_zero {d : ℕ} (b : Fin d → L) :
    adjointParameterProduct b 0 = 1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change exp ((0 : ℝ) • continuousRealLieAdjoint (b 0)) *
      adjointParameterProduct (fun i : Fin d ↦ b i.succ) 0 = 1
    rw [zero_smul, exp_zero, one_mul, ih]

theorem adjointParameterDirection_zero {d : ℕ} (b : Fin d → L) (v : Fin d → ℝ) :
    adjointParameterDirection b 0 v = ∑ i, v i • b i := by
  induction d with
  | zero => simp [adjointParameterDirection]
  | succ d ih =>
    change v 0 • b 0 + exp ((0 : ℝ) • continuousRealLieAdjoint (b 0))
      (adjointParameterDirection (fun i : Fin d ↦ b i.succ) 0 (fun i : Fin d ↦ v i.succ)) = _
    rw [zero_smul, exp_zero, one_apply_eq_self, ih, Fin.sum_univ_succ]

private theorem hasDerivAt_adjointParameterProduct_line {d : ℕ} (b : Fin d → L)
    (p v : Fin d → ℝ) (y : L) :
    HasDerivAt (fun t : ℝ ↦ adjointParameterProduct b (p + t • v) y)
      ⁅adjointParameterDirection b p v, adjointParameterProduct b p y⁆ 0 := by
  induction d with
  | zero =>
    simpa [adjointParameterDirection, adjointParameterProduct, one_apply_eq_self] using
      hasDerivAt_const (0 : ℝ) y
  | succ d ih =>
    let A := continuousRealLieAdjoint (b 0)
    let B := adjointParameterProduct (fun i : Fin d ↦ b i.succ) (parameterTail d p)
    let c := adjointParameterDirection (fun i : Fin d ↦ b i.succ) (parameterTail d p) (parameterTail d v)
    have hp : HasDerivAt (fun t : ℝ ↦ p 0 + t * v 0) (v 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v 0)).const_add (p 0)
    have he := (hasDerivAt_exp_smul_const' A (p 0)).scomp_of_eq 0 hp (by simp)
    have hf := ih (fun i : Fin d ↦ b i.succ) (parameterTail d p) (parameterTail d v)
    have h := he.clm_apply hf
    simp only [Function.comp_apply, zero_mul, zero_smul, add_zero] at h
    change HasDerivAt (fun t : ℝ ↦ adjointParameterProduct b (p + t • v) y)
      ((v 0 • (A * exp (p 0 • A))) (B y) + exp (p 0 • A) ⁅c, B y⁆) 0 at h
    change HasDerivAt (fun t : ℝ ↦ adjointParameterProduct b (p + t • v) y)
      ⁅v 0 • b 0 + exp (p 0 • A) c, exp (p 0 • A) (B y)⁆ 0
    rw [add_lie, smul_lie, ← exp_continuousRealLieAdjoint_map_lie (b 0) c (B y) (p 0)]
    exact h

/-- Differentiating the parameter product gives the adjoint field with a
smoothly varying parameter. -/
theorem fderiv_adjointParameterProduct_apply {d : ℕ} (b : Fin d → L)
    (p v : Fin d → ℝ) (y : L) :
    fderiv ℝ (adjointParameterProduct b) p v y =
      ⁅adjointParameterDirection b p v, adjointParameterProduct b p y⁆ := by
  let F := adjointParameterProduct b
  let a (t : ℝ) := p + t • v
  have ha : HasDerivAt a v 0 := by
    simpa [a] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have hF : HasFDerivAt F (fderiv ℝ F p) (a 0) := by
    simpa [a] using ((contDiff_adjointParameterProduct b).differentiable (by simp) p).hasFDerivAt
  have h := (ContinuousLinearMap.apply ℝ L y).hasFDerivAt.comp_hasDerivAt 0
    (hF.comp_hasDerivAt 0 ha)
  exact h.unique (hasDerivAt_adjointParameterProduct_line b p v y)

end Langlands.Algebra
