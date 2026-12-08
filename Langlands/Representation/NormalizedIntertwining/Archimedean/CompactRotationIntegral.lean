import Langlands.Representation.NormalizedIntertwining.Archimedean.CompactRotationSum
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Group.Integral

/-! # Integration of the compact rotation derivatives -/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator Topology

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean LeviTensor MeasureTheory

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type} [RCLike F] {N : ℕ}

private abbrev Mat (F : Type) (N : ℕ) := Matrix (Fin N) (Fin N) F

private def compactExponential (W : Mat F N) (hW : W ∈ skewAdjoint (Mat F N))
    (r : ℝ) : unitaryCompact F N :=
  ⟨expCurve F W r, expCurve_mem_unitaryCompact hW r⟩

private theorem compactExponential_add (W : Mat F N) (hW : W ∈ skewAdjoint (Mat F N))
    (r t : ℝ) : compactExponential W hW (r + t) =
      compactExponential W hW r * compactExponential W hW t := by
  apply Subtype.ext
  apply Units.ext
  change NormedSpace.exp ((r + t) • W) = NormedSpace.exp (r • W) * NormedSpace.exp (t • W)
  rw [add_smul, Matrix.exp_add_of_commute _ _ ((Commute.refl W).smul_left r |>.smul_right t)]

private theorem continuous_compactVal :
    Continuous fun k : unitaryCompact F N => (k.val : Mat F N) :=
  Units.continuous_val.comp continuous_subtype_val

private theorem continuous_compactConjugate (X : Mat F N) :
    Continuous (compactConjugate X) := by
  have h : Continuous fun k : unitaryCompact F N => (↑(k.val⁻¹) : Mat F N) :=
    Units.continuous_val.comp (continuous_inv.comp continuous_subtype_val)
  exact (continuous_compactVal.mul continuous_const).mul h

private theorem hasDerivAt_compactConjugate (X W : Mat F N)
    (hW : W ∈ skewAdjoint (Mat F N)) (k : unitaryCompact F N) :
    HasDerivAt (fun r => compactConjugate X (compactExponential W hW r * k))
      (W * compactConjugate X k - compactConjugate X k * W) 0 := by
  let E (r : ℝ) := (expCurve F W r : Mat F N)
  have hE : HasDerivAt E W 0 := hasDerivAt_expCurve W
  have hE0 : E 0 = 1 := by simp [E, expCurve_zero]
  have hstar : star W = -W := skewAdjoint.mem_iff.mp hW
  have hd := (hE.mul_const (compactConjugate X k)).mul hE.star
  have hd' : HasDerivAt (fun r => E r * compactConjugate X k * star (E r))
      (W * compactConjugate X k - compactConjugate X k * W) 0 := by
    exact hd.congr_deriv (by simp [hE0, hstar, sub_eq_add_neg])
  apply hd'.congr_of_eventuallyEq
  refine Filter.Eventually.of_forall fun r => ?_
  change (E r * (k.val : Mat F N)) * X *
    (↑((expCurve F W r * k.val)⁻¹) : Mat F N) = _
  rw [mul_inv_rev, Units.val_mul, inv_val_eq_star (expCurve_mem_unitaryCompact hW r)]
  simp only [compactConjugate, E, mul_assoc]

private def rotationDerivative (ψ : Langlands.GeneralLinear N F → ℂ) (X : Mat F N)
    (a b : Fin N) (c : F) (e : F →L[ℝ] ℝ) (k : unitaryCompact F N) : ℂ :=
  let Y := compactConjugate X k
  let W := compactRotation a b c
  (e ((W * Y - Y * W) b a) : ℂ) * ψ k +
    (e (Y b a) : ℂ) * fderiv ℝ (unitsExtension ψ) (k.val : Mat F N) (W * (k.val : Mat F N))

private theorem continuous_rotationDerivative {ψ : Langlands.GeneralLinear N F → ℂ}
    (hψ : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ ψ) (X : Mat F N) (a b : Fin N) (c : F)
    (e : F →L[ℝ] ℝ) : Continuous (rotationDerivative ψ X a b c e) := by
  let W := compactRotation a b c
  have hY := continuous_compactConjugate X
  have hW : Continuous fun k => W * compactConjugate X k - compactConjugate X k * W :=
    (continuous_const.mul hY).sub (hY.mul continuous_const)
  have he := Complex.continuous_ofReal.comp
    (e.continuous.comp (contDiff_matrixEntry (F := F) b a).continuous)
  have hD := (contDiffOn_unitsExtension hψ).continuousOn_fderiv_of_isOpen
    isOpen_setOf_isUnit_matrix (by simp)
  exact ((he.comp hW).mul (hψ.continuous.comp continuous_subtype_val)).add
    ((he.comp hY).mul ((hD.comp_continuous continuous_compactVal fun k => Units.isUnit k.val).clm_apply
      (continuous_const.mul continuous_compactVal)))

section Integral

variable [MeasurableSpace (unitaryCompact F N)] [OpensMeasurableSpace (unitaryCompact F N)]
  [MeasurableMul (unitaryCompact F N)] (μ : Measure (unitaryCompact F N))
  [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]

omit [MeasurableMul (unitaryCompact F N)] [μ.IsMulLeftInvariant] in
private theorem integrable_continuous {f : unitaryCompact F N → ℂ} (hf : Continuous f) :
    Integrable f μ := by
  let : CompactSpace (unitaryCompact F N) := compactSpace_unitaryCompact_rclike N
  exact integrableOn_univ.mp
    (hf.continuousOn.integrableOn_compact' isCompact_univ MeasurableSet.univ)

private theorem integral_eq_zero_of_hasDerivAt_left (γ : ℝ → unitaryCompact F N)
    (h0 : γ 0 = 1) (hγ : ∀ r t, γ (r + t) = γ r * γ t)
    {Ψ D : unitaryCompact F N → ℂ} (hΨ : Continuous Ψ) (hD : Continuous D)
    (hderiv : ∀ k, HasDerivAt (fun r => Ψ (γ r * k)) (D k) 0) :
    ∫ k, D k ∂μ = 0 := by
  let : CompactSpace (unitaryCompact F N) := compactSpace_unitaryCompact_rclike N
  have hall (k : unitaryCompact F N) (t : ℝ) :
      HasDerivAt (fun r => Ψ (γ r * k)) (D (γ t * k)) t := by
    have h := hderiv (γ t * k)
    rw [← sub_self t] at h
    refine (h.comp_sub_const t t).congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)
    change Ψ (γ r * k) = Ψ (γ (r - t) * (γ t * k))
    rw [← mul_assoc, ← hγ, sub_add_cancel]
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hD.continuousOn
  have hcont (t : ℝ) : Continuous fun k => Ψ (γ t * k) :=
    hΨ.comp (continuous_const.mul continuous_id)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun t k => Ψ (γ t * k)) (F' := fun t k => D (γ t * k)) (x₀ := 0)
    (bound := fun _ => C) Filter.univ_mem
    (Filter.Eventually.of_forall fun t => (hcont t).aestronglyMeasurable)
    (integrable_continuous μ (hcont 0))
    ((hD.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun k t _ => hC (γ t * k) (Set.mem_univ _))
    (integrable_const C)
    (Filter.Eventually.of_forall fun k t _ => hall k t)
  have hconst : (fun t => ∫ k, Ψ (γ t * k) ∂μ) = fun _ => ∫ k, Ψ k ∂μ := by
    funext t
    exact integral_mul_left_eq_self Ψ (γ t)
  have hd := key.2
  rw [hconst] at hd
  simpa only [h0, one_mul] using hd.unique (hasDerivAt_const (0 : ℝ) (∫ k, Ψ k ∂μ))

private theorem integral_rotationDerivative {ψ : Langlands.GeneralLinear N F → ℂ}
    (hψ : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ ψ)
    (X : Mat F N) (a b : Fin N) (c : F) (e : F →L[ℝ] ℝ) :
    ∫ k, rotationDerivative ψ X a b c e k ∂μ = 0 := by
  let W := compactRotation a b c
  have hW := compactRotation_mem_skewAdjoint a b c
  let γ := compactExponential W hW
  have h0 : γ 0 = 1 := Subtype.ext (expCurve_zero W)
  let ℓ := e.comp (Matrix.entryLinearMap ℝ F b a).toContinuousLinearMap
  have hΨ : Continuous fun k : unitaryCompact F N => (ℓ (compactConjugate X k) : ℂ) * ψ k :=
    (Complex.continuous_ofReal.comp (ℓ.continuous.comp (continuous_compactConjugate X))).mul
      (hψ.continuous.comp continuous_subtype_val)
  refine integral_eq_zero_of_hasDerivAt_left μ γ h0 (compactExponential_add W hW)
    hΨ (continuous_rotationDerivative hψ X a b c e) fun k => ?_
  have hc := ℓ.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_compactConjugate X W hW k)
  have hd := hc.ofReal_comp.mul (hasDerivAt_left_expCurve hψ W k.val)
  have hγ0 : compactExponential W hW 0 = 1 := h0
  exact hd.congr_deriv (by
    simp only [Function.comp_apply, expCurve_zero, one_mul, hγ0, rotationDerivative]
    rfl)

end Integral

private theorem finrank_real_rclike :
    (Module.finrank ℝ F : ℝ) = 1 + RCLike.im (RCLike.I : F) := by
  rcases (RCLike.I_eq_zero_or_im_I_eq_one :
    (RCLike.I : F) = 0 ∨ RCLike.im (RCLike.I : F) = 1) with h | h
  · have he := (RCLike.realLinearIsometryEquiv h).toLinearEquiv.finrank_eq
    simp [he, h]
  · have he := (RCLike.complexLinearIsometryEquiv h).toLinearEquiv.finrank_eq
    norm_num [he, h, Complex.finrank_real_complex]

private theorem rotationDerivative_re_add_im (ψ : Langlands.GeneralLinear N F → ℂ)
    (X : Mat F N) {a b : Fin N} (hab : a ≠ b) (k : unitaryCompact F N) :
    rotationDerivative ψ X a b (1 : F) RCLike.reCLM k +
        rotationDerivative ψ X a b RCLike.I RCLike.imCLM k =
      ((((Module.finrank ℝ F : ℝ) *
          RCLike.re (compactConjugate X k a a - compactConjugate X k b b)) : ℝ) : ℂ) * ψ k +
        fderiv ℝ (unitsExtension ψ) (k.val : Mat F N)
          ((RCLike.re (compactConjugate X k b a) • compactRotation a b (1 : F) +
            RCLike.im (compactConjugate X k b a) • compactRotation a b RCLike.I) *
            (k.val : Mat F N)) := by
  simp only [rotationDerivative, compactRotation_comm_apply _ hab, RCLike.reCLM_apply,
    RCLike.imCLM_apply, one_mul, add_mul, smul_mul_assoc, map_add, map_smul, Complex.real_smul,
    finrank_real_rclike (F := F), RCLike.mul_im, RCLike.I_re, zero_mul, zero_add,
    Complex.ofReal_mul, Complex.ofReal_add]
  ring

/-- The modulus term and the compact directional derivative cancel upon integration. -/
theorem integral_modularTrace_add_compactPart
    [MeasurableSpace (unitaryCompact F N)] [OpensMeasurableSpace (unitaryCompact F N)]
    [MeasurableMul (unitaryCompact F N)] (μ : Measure (unitaryCompact F N))
    [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]
    {ψ : Langlands.GeneralLinear N F → ℂ} (hψ : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ ψ)
    (B : BlockShape N) (X : Mat F N) :
    (∫ k : unitaryCompact F N, (parabolicModularTrace B (compactConjugate X k) : ℂ) * ψ k +
      fderiv ℝ (unitsExtension ψ) (k.val : Mat F N)
        (compactPart B (compactConjugate X k) * (k.val : Mat F N)) ∂μ) = 0 := by
  let T (a b : Fin N) (k : unitaryCompact F N) : ℂ :=
    if B.coordinateBlock a < B.coordinateBlock b then
      rotationDerivative ψ X a b (1 : F) RCLike.reCLM k +
        rotationDerivative ψ X a b RCLike.I RCLike.imCLM k
    else 0
  have hp (k : unitaryCompact F N) :
      (parabolicModularTrace B (compactConjugate X k) : ℂ) * ψ k +
        fderiv ℝ (unitsExtension ψ) (k.val : Mat F N)
          (compactPart B (compactConjugate X k) * (k.val : Mat F N)) =
      ∑ a, ∑ b, T a b k := by
    rw [parabolicModularTrace_eq_sum, compactPart_eq_sum_rotations]
    simp only [Complex.ofReal_sum, Finset.sum_mul, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    by_cases hab : B.coordinateBlock a < B.coordinateBlock b
    · have hne : a ≠ b := fun he => (lt_irrefl _ (he ▸ hab))
      simp only [T, hab, ↓reduceIte]
      exact (rotationDerivative_re_add_im ψ X hne k).symm
    · simp [T, hab]
  have hT (a b : Fin N) : Continuous (T a b) :=
    continuous_if_const _ (fun _ => (continuous_rotationDerivative hψ X a b _ _).add
      (continuous_rotationDerivative hψ X a b _ _)) (fun _ => continuous_const)
  simp_rw [hp]
  rw [integral_finsetSum _ fun a _ =>
    integrable_continuous μ (continuous_finsetSum _ fun b _ => hT a b)]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => integrable_continuous μ (hT a b)]
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases hab : B.coordinateBlock a < B.coordinateBlock b
  · simp only [T, hab, ↓reduceIte]
    rw [integral_add (integrable_continuous μ (continuous_rotationDerivative hψ X a b _ _))
      (integrable_continuous μ (continuous_rotationDerivative hψ X a b _ _)),
      integral_rotationDerivative μ hψ, integral_rotationDerivative μ hψ, add_zero]
  · simp [T, hab]

end Langlands.NormalizedIntertwining.Archimedean
