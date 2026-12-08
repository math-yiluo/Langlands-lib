import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviTransfer
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! # Infinitesimal inducing characters -/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator Polynomial

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean LeviTensor

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N}

private theorem hasDerivAt_det_at_one {m : ℕ}
    {γ : ℝ → Matrix (Fin m) (Fin m) F} {Y : Matrix (Fin m) (Fin m) F}
    (hγ : HasDerivAt γ Y 0) (hγ₀ : γ 0 = 1) :
    HasDerivAt (fun r => (γ r).det) Y.trace 0 := by
  let p : F[X] := Matrix.det
    ((1 : Matrix (Fin m) (Fin m) F[X]) + (Polynomial.X : F[X]) • Y.map Polynomial.C)
  have hline₀ := p.hasDerivAt (0 : F)
  have hline := (hline₀.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq 0
    (RCLike.ofRealCLM : ℝ →L[ℝ] F).hasDerivAt (by simp)
  have hl (r : ℝ) : p.eval (RCLike.ofReal r) = Matrix.det (1 + r • Y) := by
    dsimp only [p]
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext a b
    simp [Matrix.one_apply, Matrix.map_apply, Matrix.smul_apply, RCLike.real_smul_eq_coe_mul]
    split_ifs <;> simp only [Polynomial.eval_one, Polynomial.eval_zero, mul_comm]
  have hline' : HasDerivAt (fun r : ℝ => Matrix.det (1 + r • Y)) Y.trace 0 := by
    convert hline.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => (hl r).symm) using 1
    simp [p, Matrix.derivative_det_one_add_X_smul]
  have hd := (contDiff_det_field (F := F) (n := m)).differentiable (by simp)
  have hc := (hd 1).hasFDerivAt
  have h₁ := hc.comp_hasDerivAt_of_eq 0
    ((hasDerivAt_id (0 : ℝ)).smul_const Y |>.const_add 1) (by simp)
  rw [one_smul] at h₁
  have he := h₁.unique hline'
  have hu := hc.comp_hasDerivAt_of_eq 0 hγ hγ₀.symm
  rwa [he] at hu

private theorem hasDerivAt_detCharacter_at_one {m : ℕ}
    {γ : ℝ → Langlands.GeneralLinear m F} {Y : Matrix (Fin m) (Fin m) F}
    (hγ : HasDerivAt (fun r => (γ r : Matrix (Fin m) (Fin m) F)) Y 0)
    (hγ₀ : γ 0 = 1) (z : ℂ) :
    HasDerivAt (fun r => detCharacter F m z (γ r))
      (((Module.finrank ℝ F : ℝ) * RCLike.re Y.trace : ℝ) * z) 0 := by
  have hd := hasDerivAt_det_at_one hγ (by simp [hγ₀])
  have hr := (RCLike.reCLM : F →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 hd
  have hi := (RCLike.imCLM : F →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 hd
  have hs := (hr.mul hr).add (hi.mul hi)
  have hsqrt := hs.sqrt (by simp [hγ₀, RCLike.reCLM_apply, RCLike.imCLM_apply])
  have hn : HasDerivAt (fun r => ‖(γ r : Matrix (Fin m) (Fin m) F).det‖)
      (RCLike.re Y.trace) 0 := by
    convert hsqrt using 1
    · funext r
      simp [RCLike.reCLM_apply, RCLike.imCLM_apply, ← RCLike.norm_sq_eq_def]
    · simp [RCLike.reCLM_apply, RCLike.imCLM_apply, hγ₀]
  have hlog := (hn.pow (Module.finrank ℝ F)).log (by simp [hγ₀])
  have he := (hlog.ofReal_comp.mul_const z).cexp
  have hchar (r : ℝ) : detCharacter F m z (γ r) =
      Complex.exp ((Real.log (‖(γ r : Matrix (Fin m) (Fin m) F).det‖ ^
        Module.finrank ℝ F) : ℂ) * z) := by
    have hp : 0 < ‖(γ r : Matrix (Fin m) (Fin m) F).det‖ ^ Module.finrank ℝ F :=
      pow_pos (norm_pos_iff.mpr ((Matrix.isUnit_iff_isUnit_det _).mp (γ r).isUnit).ne_zero) _
    rw [detCharacter, normalizedDeterminantAbs_apply,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne'), ← Complex.ofReal_log hp.le]
  simpa [hγ₀] using he.congr_of_eventuallyEq (Filter.Eventually.of_forall hchar)

/-- The derivative of the inducing character along a parabolic exponential is its
  exponent on each block times the real trace in that block, with the local-field
  normalization of the determinant. -/
theorem hasDerivAt_inducingCharacter_leviExpCurve (s : Fin B.length → ℂ)
    {Z : Matrix (Fin N) (Fin N) F} (hZ : Z.BlockTriangular B.coordinateBlock) :
    HasDerivAt (fun r => inducingCharacter B s (leviExpCurve B hZ r))
      (∑ i, (((Module.finrank ℝ F : ℝ) * RCLike.re (diagBlock B Z i).trace : ℝ) : ℂ) *
        (s i + (blockHalfExponent B.size i : ℂ))) 0 := by
  have h i := hasDerivAt_detCharacter_at_one (hasDerivAt_leviExpCurve B hZ i)
    (by rw [leviExpCurve_zero]; rfl) (s i + (blockHalfExponent B.size i : ℂ))
  simpa [inducingCharacter, detCharacter, leviExpCurve_zero, normalizedDeterminantAbs_apply]
    using HasDerivAt.fun_finsetProd (fun i (_ : i ∈ Finset.univ) => h i)

end Langlands.NormalizedIntertwining.Archimedean
