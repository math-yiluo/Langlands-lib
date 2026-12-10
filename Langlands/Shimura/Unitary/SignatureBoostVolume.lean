import Langlands.Shimura.Unitary.SignatureBoostSymplectic
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Flat volume in rectangular coordinates

The derivative preserves a nondegenerate pairing. Taking determinants
in a real basis and using change of variables gives volume invariance.
-/

open Matrix MeasureTheory
open scoped ComplexOrder ContDiff Matrix.Norms.L2Operator

namespace Langlands.Shimura

noncomputable section

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

local notation "Cross" => Matrix α β ℂ
local notation "Full" => Matrix (α ⊕ β) (α ⊕ β) ℂ
local notation "J" => signatureSplitForm α β

omit [DecidableEq α] [DecidableEq β] in
theorem signatureBoostTraceForm_nondegenerate :
    (signatureBoostTraceForm : LinearMap.BilinForm ℝ Cross).Nondegenerate := by
  apply LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft
  intro U hU
  let z := trace (Uᴴ * U)
  have hr : z.re = 0 := by
    have h := hU (Complex.I • U)
    rw [signatureBoostTraceForm_apply, Matrix.mul_smul, trace_smul] at h
    simpa only [smul_eq_mul, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul,
      one_mul, zero_add, z] using h
  have hstar : star z = z := by
    dsimp only [z]
    rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
  have hi : z.im = 0 := by
    have h := congrArg Complex.im hstar
    simp only [Complex.star_def, Complex.conj_im] at h
    linarith
  apply trace_conjTranspose_mul_self_eq_zero_iff.mp
  exact Complex.ext (by simpa only [Complex.zero_re] using hr)
    (by simpa only [Complex.zero_im] using hi)

theorem abs_det_fderiv_signatureBoostAction {g : Full} (hg : gᴴ * J * g = J)
    (B : Cross) : |(fderiv ℝ (signatureBoostAction g) B).det| = 1 := by
  let b := Module.finBasis ℝ Cross
  let d : Cross →ₗ[ℝ] Cross := (fderiv ℝ (signatureBoostAction g) B).toLinearMap
  let pair : LinearMap.BilinForm ℝ Cross := signatureBoostTraceForm
  have hc : pair.comp d d = pair := by
    ext U V
    exact signatureBoostTraceForm_fderiv_action hg B U V
  have hm := congrArg (LinearMap.BilinForm.toMatrix b) hc
  rw [LinearMap.BilinForm.toMatrix_comp b b pair d d] at hm
  have hd := congrArg (fun M : Matrix (Fin (Module.finrank ℝ Cross))
      (Fin (Module.finrank ℝ Cross)) ℝ => M.det) hm
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, LinearMap.det_toMatrix] at hd
  have hn : (LinearMap.BilinForm.toMatrix b pair).det ≠ 0 :=
    (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp signatureBoostTraceForm_nondegenerate
  have hd₂ : LinearMap.det d ^ 2 = 1 := by
    apply mul_right_cancel₀ hn
    calc
      LinearMap.det d ^ 2 * (LinearMap.BilinForm.toMatrix b pair).det =
          LinearMap.det d * (LinearMap.BilinForm.toMatrix b pair).det * LinearMap.det d := by ring
      _ = 1 * (LinearMap.BilinForm.toMatrix b pair).det := by rw [one_mul]; exact hd
  change |LinearMap.det d| = 1
  exact (abs_pow_eq_one _ (by decide : (2 : ℕ) ≠ 0)).mp (by rw [hd₂, abs_one])

/-- The rectangular action as a homeomorphism, with inverse action by the
inverse split-signature matrix. -/
def signatureBoostActionHomeomorph {g : Full} (hg : gᴴ * J * g = J) : Cross ≃ₜ Cross where
  toFun := signatureBoostAction g
  invFun := signatureBoostAction g⁻¹
  left_inv := signatureBoostAction_inv_apply hg
  right_inv B := by
    rw [← signatureBoostAction_mul hg (signatureSplitForm_preserves_inv hg),
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det g).mp (isUnit_of_signatureSplitForm hg)),
      signatureBoostAction_one]
  continuous_toFun := (contDiff_signatureBoostAction hg).continuous
  continuous_invFun := (contDiff_signatureBoostAction (signatureSplitForm_preserves_inv hg)).continuous

/-- Each matrix preserving the signature form acts by a volume-preserving
map in the rectangular coordinates. -/
theorem measurePreserving_signatureBoostAction [MeasurableSpace Cross] [BorelSpace Cross]
    {g : Full} (hg : gᴴ * J * g = J)
    (μ : Measure Cross) [μ.IsAddHaarMeasure] :
    MeasurePreserving (signatureBoostAction g) μ μ := by
  let f := signatureBoostActionHomeomorph hg
  have hf := (contDiff_signatureBoostAction hg).differentiable (by simp)
  refine ⟨f.continuous.measurable, ?_⟩
  have he := map_withDensity_abs_det_fderiv_eq_addHaar μ
    (s := Set.univ) MeasurableSet.univ.nullMeasurableSet
    (fun B _ => (hf B).hasFDerivAt.hasFDerivWithinAt) f.injective.injOn
  have hd : (fun B => ENNReal.ofReal |(fderiv ℝ (signatureBoostAction g) B).det|) = fun _ => 1 := by
    funext B
    rw [abs_det_fderiv_signatureBoostAction hg B, ENNReal.ofReal_one]
  have hone : μ.withDensity (fun _ => 1) = μ := withDensity_one
  have hr : Set.range (signatureBoostAction g) = Set.univ := f.surjective.range_eq
  rwa [hd, Measure.restrict_univ, hone, Set.image_univ, hr, Measure.restrict_univ] at he

end

end Langlands.Shimura
