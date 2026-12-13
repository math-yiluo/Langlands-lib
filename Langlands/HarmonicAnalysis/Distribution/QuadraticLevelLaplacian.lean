import Langlands.HarmonicAnalysis.Distribution.BilinFormLaplacianWeightedTest
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! # The quadratic operator on a test times a function of a quadratic level -/

noncomputable section

open Module TopologicalSpace
open scoped ContDiff Distributions
open Langlands.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.HarmonicAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Ω : Opens E} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The quadratic level of a linear projection relative to a bilinear form. -/
def projectedQuadraticLevel (B : LinearMap.BilinForm ℝ E) (P : E →L[ℝ] E) (x : E) : ℝ :=
  B (P x) x

theorem contDiff_projectedQuadraticLevel (B : LinearMap.BilinForm ℝ E) (P : E →L[ℝ] E) :
    ContDiff ℝ ∞ (projectedQuadraticLevel B P) :=
  (B.toContinuousBilinearMap.contDiff.comp P.contDiff).clm_apply contDiff_id

variable (B : LinearMap.BilinForm ℝ E) (P : E →L[ℝ] E)
  (hP : ∀ x y, B (P x) y = B (P y) x)

local notation "q" => projectedQuadraticLevel B P

include hP in
theorem fderiv_projectedQuadraticLevel (x u : E) :
    fderiv ℝ q x u = 2 * B (P x) u := by
  have h := (B.toContinuousBilinearMap.hasFDerivAt.comp x P.hasFDerivAt).clm_apply
    (hasFDerivAt_id (𝕜 := ℝ) x)
  have he := DFunLike.congr_fun h.fderiv u
  change fderiv ℝ q x u = B (P x) u + B (P u) x at he
  rw [he, hP u x, two_mul]

include hP in
private theorem fderiv_level_comp {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (x u : E) :
    fderiv ℝ (θ ∘ q) x u = 2 * deriv θ (q x) * B (P x) u := by
  have h := (hθ.differentiable (by simp) (q x)).hasDerivAt.comp_hasFDerivAt x
    (((contDiff_projectedQuadraticLevel B P).differentiable (by simp) x).hasFDerivAt)
  rw [h.fderiv, smul_apply, smul_eq_mul, fderiv_projectedQuadraticLevel B P hP]
  ring

omit [FiniteDimensional ℝ E] in
private theorem laplacian_sum_derivatives
    (B : LinearMap.BilinForm ℝ E) (hB : B.Nondegenerate) (b : Basis ι ℝ E)
    {g : E → ℝ} {x : E} (hg : ContDiffAt ℝ ∞ g x) :
    bilinFormLaplacian B hB b g x =
      ∑ i, fderiv ℝ (fun y ↦ fderiv ℝ g y (B.dualBasis hB b i)) x (b i) := by
  simp only [bilinFormLaplacian, iteratedFDeriv_two_apply, Fin.snoc_apply_zero,
    show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let eval := ContinuousLinearMap.apply ℝ ℝ (B.dualBasis hB b i)
  have h := ((hg.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  change _ = fderiv ℝ (eval ∘ fderiv ℝ g) x (b i)
  rw [(eval.hasFDerivAt.comp x h).fderiv, ContinuousLinearMap.comp_apply]
  exact (hg.isSymmSndFDerivAt (by simp)) (B.dualBasis hB b i) (b i)


include hP in
private theorem second_level_comp {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (x u v : E) :
    fderiv ℝ (fun y => fderiv ℝ (θ ∘ q) y v) x u =
      4 * deriv (deriv θ) (q x) * (B (P x) u * B (P x) v) +
      2 * deriv θ (q x) * B (P u) v := by
  let l := (B (P v)).toContinuousLinearMap
  have he : (fun y => fderiv ℝ (θ ∘ q) y v) = fun y => 2 * (deriv θ ∘ q) y * l y := by
    funext y
    rw [fderiv_level_comp B P hP hθ, hP y v]
    rfl
  have hd : ContDiff ℝ ∞ (deriv θ) := (contDiff_infty_iff_deriv.mp hθ).2
  have h := ((((hd.comp (contDiff_projectedQuadraticLevel B P)).differentiable
    (by simp) x).hasFDerivAt.const_mul 2).mul l.hasFDerivAt).fderiv
  change fderiv ℝ (fun y => 2 * (deriv θ ∘ q) y * l y) x = _ at h
  rw [he, h]
  simp only [add_apply, smul_apply, smul_eq_mul, fderiv_level_comp B P hP hd, Function.comp_apply]
  change 2 * deriv θ (q x) * B (P v) u + B (P v) x *
    (2 * (2 * deriv (deriv θ) (q x) * B (P x) u)) = _
  rw [hP v u, hP v x]
  ring

omit [FiniteDimensional ℝ E] in
private theorem second_mul {f g : E → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (x u v : E) :
    fderiv ℝ (fun y => fderiv ℝ (f * g) y v) x u =
      f x * fderiv ℝ (fun y => fderiv ℝ g y v) x u +
      g x * fderiv ℝ (fun y => fderiv ℝ f y v) x u +
      fderiv ℝ f x u * fderiv ℝ g x v + fderiv ℝ g x u * fderiv ℝ f x v := by
  have he : (fun y => fderiv ℝ (f * g) y v) = fun y =>
      f y * fderiv ℝ g y v + g y * fderiv ℝ f y v := by
    funext y
    rw [((hf.differentiable (by simp) y).hasFDerivAt.mul
      (hg.differentiable (by simp) y).hasFDerivAt).fderiv]
    rfl
  have hd {w : E → ℝ} (hw : ContDiff ℝ ∞ w) : DifferentiableAt ℝ (fun y => fderiv ℝ w y v) x :=
    ((hw.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).differentiable (by simp) x
  have h := (((hf.differentiable (by simp) x).hasFDerivAt.mul (hd hg).hasFDerivAt).add
    ((hg.differentiable (by simp) x).hasFDerivAt.mul (hd hf).hasFDerivAt)).fderiv
  change fderiv ℝ (fun y => f y * fderiv ℝ g y v + g y * fderiv ℝ f y v) x = _ at h
  rw [he, h]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

set_option maxHeartbeats 800000 in
include hP in
/-- Chain and product rules for a scalar weight on the projected quadratic level. -/
theorem bilinFormLaplacianTestCLM_projectedQuadraticLevel
    (hPP : ∀ x, P (P x) = P x) (hB : B.Nondegenerate) (hs : B.IsSymm)
    (b : Basis ι ℝ E) {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (f : 𝓓(Ω, ℝ)) (x : E) :
    let L := bilinFormLaplacianTestCLM (Ω := Ω) B hB b
    L (localScalarMultiplierCLM (hθ.comp (contDiff_projectedQuadraticLevel B P)).contDiffOn f) x =
      θ (q x) * L f x + 4 * deriv θ (q x) * fderiv ℝ f x (P x) +
      (2 * LinearMap.trace ℝ E P.toLinearMap * deriv θ (q x) +
        4 * q x * deriv (deriv θ) (q x)) * f x := by
  intro L
  let d := B.dualBasis hB b
  let g := θ ∘ q
  have hg : ContDiff ℝ ∞ g := hθ.comp (contDiff_projectedQuadraticLevel B P)
  have he : (localScalarMultiplierCLM hg.contDiffOn f : E → ℝ) = (f : E → ℝ) * g :=
    funext (localScalarMultiplierCLM_apply _ _)
  have h₁ (l : E →L[ℝ] ℝ) : ∑ i, l (b i) * B (P x) (d i) = l (P x) := by
    have hd (i : ι) : B (P x) (d i) = b.repr (P x) i :=
      (hs.eq _ _).trans (bilinForm_dualBasis_apply_eq_repr B hB b i _)
    simp_rw [hd, mul_comm (l _), ← smul_eq_mul, ← map_smul]
    rw [← map_sum, b.sum_repr]
  have h₂ : ∑ i, B (P x) (b i) * fderiv ℝ f x (d i) = fderiv ℝ f x (P x) := by
    have hd (i : ι) : B (P x) (b i) = d.repr (P x) i := by
      rw [LinearMap.BilinForm.dualBasis_repr_apply]
    simp_rw [hd, ← smul_eq_mul, ← map_smul]
    rw [← map_sum, d.sum_repr]
  have hq : ∑ i, B (P x) (b i) * B (P x) (d i) = q x := by
    have h := h₁ (B (P x)).toContinuousLinearMap
    change _ = B (P x) (P x) at h
    exact h.trans ((hP x (P x)).trans (by rw [hPP]; rfl))
  have ht : ∑ i, B (P (b i)) (d i) = LinearMap.trace ℝ E P.toLinearMap := by
    rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
    exact (hs.eq _ _).trans (bilinForm_dualBasis_apply_eq_repr B hB b i _)
  have hp (i : ι) : fderiv ℝ (fun y => fderiv ℝ ((f : E → ℝ) * g) y (d i)) x (b i) =
      f x * (4 * deriv (deriv θ) (q x) * (B (P x) (b i) * B (P x) (d i)) +
        2 * deriv θ (q x) * B (P (b i)) (d i)) +
      θ (q x) * fderiv ℝ (fun y => fderiv ℝ f y (d i)) x (b i) +
      2 * deriv θ (q x) * (fderiv ℝ f x (b i) * B (P x) (d i)) +
      2 * deriv θ (q x) * (B (P x) (b i) * fderiv ℝ f x (d i)) := by
    rw [second_mul f.contDiff hg, second_level_comp B P hP hθ,
      fderiv_level_comp B P hP hθ, fderiv_level_comp B P hP hθ]
    simp only [g, Function.comp_apply]
    ring
  unfold L
  rw [bilinFormLaplacianTestCLM_apply, bilinFormLaplacianTestCLM_apply, he,
    laplacian_sum_derivatives (g := (f : E → ℝ) * g) B hB b (f.contDiff.mul hg).contDiffAt,
    laplacian_sum_derivatives B hB b f.contDiff.contDiffAt]
  dsimp only [d] at hp h₂ hq ht h₁
  simp only [hp, Finset.sum_add_distrib, ← Finset.mul_sum, h₁, h₂, hq, ht]
  ring

end Langlands.HarmonicAnalysis
