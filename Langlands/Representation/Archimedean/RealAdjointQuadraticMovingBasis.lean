import Langlands.Representation.Archimedean.RealAdjointCentralizerChartFields
import Mathlib.Algebra.Lie.InvariantForm
import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-! # Invariant bilinear forms in a moving adjoint basis -/

noncomputable section

open Langlands.Algebra NormedSpace

set_option autoImplicit false

namespace Langlands.Archimedean

attribute [local instance 50] realLieAlgebraNorm realLieAlgebraNormedSpace

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]

private local instance : CompleteSpace L := FiniteDimensional.complete ℝ L

set_option maxHeartbeats 800000 in
/-- The exponential of an inner derivation preserves an invariant bilinear form. -/
theorem exp_continuousRealLieAdjoint_preserves_bilinForm
    (B : LinearMap.BilinForm ℝ L) (hB : B.lieInvariant L)
    (a x y : L) (t : ℝ) :
    B (exp (t • continuousRealLieAdjoint a) x) (exp (t • continuousRealLieAdjoint a) y) =
      B x y := by
  let A := continuousRealLieAdjoint a
  let F (r : ℝ) := B (exp (r • A) x) (exp (r • A) y)
  have hg (w : L) (r : ℝ) :
      HasDerivAt (fun s : ℝ ↦ exp (s • A) w) (A (exp (r • A) w)) r :=
    (ContinuousLinearMap.apply ℝ L w).hasFDerivAt.comp_hasDerivAt r
      (hasDerivAt_exp_smul_const' A r)
  have hF (r : ℝ) : HasDerivAt F 0 r := by
    have h := (B.toContinuousBilinearMap.hasFDerivAt.comp_hasDerivAt r (hg x r)).clm_apply
      (hg y r)
    change HasDerivAt F
      (B ⁅a, exp (r • A) x⁆ (exp (r • A) y) +
        B (exp (r • A) x) ⁅a, exp (r • A) y⁆) r at h
    rwa [hB, neg_add_cancel] at h
  have h := is_const_of_deriv_eq_zero (fun r ↦ (hF r).differentiableAt)
    (fun r ↦ (hF r).deriv) t 0
  simpa [F, A] using h

/-- Every ordered product of real adjoint parameters preserves the invariant form. -/
theorem adjointParameterProduct_preserves_bilinForm {d : ℕ}
    (b : Fin d → L) (p : Fin d → ℝ) (B : LinearMap.BilinForm ℝ L)
    (hB : B.lieInvariant L) (x y : L) :
    B (adjointParameterProduct b p x) (adjointParameterProduct b p y) = B x y := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [adjointParameterProduct]
    simp only [mul_apply_eq_comp,
      exp_continuousRealLieAdjoint_preserves_bilinForm B hB, ih]

/-- The parameter product as an isometric equivalence of the invariant bilinear form. -/
def realAdjointParameterBilinIsometry {d : ℕ} (b : Fin d → L) (p : Fin d → ℝ)
    (B : LinearMap.BilinForm ℝ L) (hB : B.lieInvariant L) : B.IsometryEquiv B where
  toLinearEquiv := (realAdjointParameterEquiv b p).toLinearEquiv
  map_app' x y := by
    change B (realAdjointParameterEquiv b p x) (realAdjointParameterEquiv b p y) = B x y
    have h (z : L) : realAdjointParameterEquiv b p z = adjointParameterProduct b p z :=
      DFunLike.congr_fun (coe_realAdjointParameterEquiv b p) z
    simp only [h, adjointParameterProduct_preserves_bilinForm b p B hB]

theorem realAdjointParameterBilinIsometry_apply {d : ℕ} (b : Fin d → L) (p : Fin d → ℝ)
    (B : LinearMap.BilinForm ℝ L) (hB : B.lieInvariant L) (x : L) :
    realAdjointParameterBilinIsometry b p B hB x = adjointParameterProduct b p x :=
  DFunLike.congr_fun (coe_realAdjointParameterEquiv b p) x

end Langlands.Archimedean
