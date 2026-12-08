import Langlands.Analysis.SmoothLinearDeterminant
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # Infinitesimal preservation of a density by a local family -/

noncomputable section

open Function Set Filter
open scoped ContDiff Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Analysis

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The first-parameter derivative at zero of a local coordinate family. -/
def localFlowVelocity (φ : ℝ × F → F) (p : F) : F :=
  fderiv ℝ φ (0, p) (1, 0)

variable [FiniteDimensional ℝ F]

/-- Differentiating the density and absolute-Jacobian transformation identity
for a family that is the identity at time zero gives zero weighted divergence. -/
theorem weightedDivergence_eq_zero_of_localDensityPreservation {φ : ℝ × F → F}
    {U : Set (ℝ × F)} (hU : IsOpen U) {p : F} (hp : ((0 : ℝ), p) ∈ U)
    (hφ : ContDiffOn ℝ ∞ φ U)
    (hφ₀ : (fun q ↦ φ (0, q)) =ᶠ[𝓝 p] id)
    {ρ : F → ℝ} (hρ : ContDiffAt ℝ 1 ρ p)
    {V : F → F} (hV : V =ᶠ[𝓝 p] localFlowVelocity φ)
    (hpres : (fun t ↦ ρ (φ (t, p)) * |(fderiv ℝ (fun q ↦ φ (t, q)) p).det|) =ᶠ[𝓝 0]
      fun _ ↦ ρ p) :
    fderiv ℝ ρ p (V p) + ρ p * LinearMap.trace ℝ F (fderiv ℝ V p).toLinearMap = 0 := by
  let tcurve (t : ℝ) := (t, p)
  let qcurve (q : F) := ((0 : ℝ), q)
  let inr : F →L[ℝ] (ℝ × F) := ContinuousLinearMap.inr ℝ ℝ F
  let P (t : ℝ) : F →L[ℝ] F := (fderiv ℝ φ (t, p)).comp inr
  have htcurve : HasDerivAt tcurve (1, 0) 0 :=
    (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) p)
  have hqcurve : HasFDerivAt qcurve inr p :=
    (hasFDerivAt_const (0 : ℝ) p).prodMk (hasFDerivAt_id p)
  have hP : P =ᶠ[𝓝 0] fun t ↦ fderiv ℝ (fun q ↦ φ (t, q)) p := by
    filter_upwards [htcurve.continuousAt.preimage_mem_nhds (hU.mem_nhds hp)] with t ht
    have hq : HasFDerivAt (fun q : F ↦ (t, q)) inr p :=
      (hasFDerivAt_const t p).prodMk (hasFDerivAt_id p)
    have hd := ((hφ.contDiffAt (hU.mem_nhds ht)).differentiableAt (by simp)).hasFDerivAt
    exact (hd.comp p hq).fderiv.symm
  have hP₀ : P 0 = 1 := by
    calc
      P 0 = fderiv ℝ (fun q ↦ φ (0, q)) p := hP.eq_of_nhds
      _ = fderiv ℝ (id : F → F) p := hφ₀.fderiv_eq
      _ = 1 := (hasFDerivAt_id p).fderiv
  let H : (ℝ × F) →L[ℝ] ((ℝ × F) →L[ℝ] F) := fderiv ℝ (fderiv ℝ φ) (0, p)
  have hH : HasFDerivAt (fderiv ℝ φ) H (0, p) :=
    (((hφ.fderiv_of_isOpen (m := ∞) hU (by simp)).contDiffAt (hU.mem_nhds hp)).differentiableAt
      (by simp)).hasFDerivAt
  have hPD : HasDerivAt P ((H (1, 0)).comp inr) 0 := by
    let C : ((ℝ × F) →L[ℝ] F) →L[ℝ] (F →L[ℝ] F) :=
      (ContinuousLinearMap.compL ℝ F (ℝ × F) F).flip inr
    have ht : HasDerivAt (fun t : ℝ ↦ fderiv ℝ φ (t, p)) (H (1, 0)) 0 :=
      hH.comp_hasDerivAt 0 htcurve
    exact C.hasFDerivAt.comp_hasDerivAt 0 ht
  have hVD : HasFDerivAt V ((ContinuousLinearMap.apply ℝ F (1, 0)).comp (H.comp inr)) p := by
    have h := (ContinuousLinearMap.apply ℝ F ((1 : ℝ), (0 : F))).hasFDerivAt.comp p
      (hH.comp p hqcurve)
    exact h.congr_of_eventuallyEq hV
  have hder : (H (1, 0)).comp inr = fderiv ℝ V p := by
    rw [hVD.fderiv]
    ext v
    change (H (1, 0)) (0, v) = (H (0, v)) (1, 0)
    exact (hφ.contDiffAt (hU.mem_nhds hp)).isSymmSndFDerivAt (by simp) (1, 0) (0, v)
  rw [hder] at hPD
  let τ := LinearMap.trace ℝ F (fderiv ℝ V p).toLinearMap
  have hdet : HasDerivAt (fun t ↦ (P t).det) τ 0 := by
    have h : HasFDerivAt (fun A : F →L[ℝ] F ↦ A.det) (continuousEndomorphismTrace F) (P 0) := by
      rw [hP₀]
      exact hasFDerivAt_continuousLinearMap_det_one
    exact h.comp_hasDerivAt 0 hPD
  have hdet₀ : (P 0).det = 1 := by
    rw [hP₀]
    exact LinearMap.det_id
  have hdetAbs : HasDerivAt (fun t ↦ |(P t).det|) τ 0 := by
    have hpos : 0 < (P 0).det := by rw [hdet₀]; norm_num
    have hd := (hasDerivAt_abs_pos hpos).comp 0 hdet
    rw [one_mul] at hd
    exact hd
  have hq₀ : φ (0, p) = p := hφ₀.eq_of_nhds
  have hφD : HasDerivAt (fun t : ℝ ↦ φ (t, p)) (V p) 0 := by
    have hd := ((hφ.contDiffAt (hU.mem_nhds hp)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt 0 htcurve
    rw [hV.eq_of_nhds]
    exact hd
  have hρD : HasFDerivAt ρ (fderiv ℝ ρ p) (φ (0, p)) := by
    rw [hq₀]
    exact (hρ.differentiableAt (by simp)).hasFDerivAt
  have hres := (hρD.comp_hasDerivAt 0 hφD).mul hdetAbs
  have hconst : (fun t ↦ ρ (φ (t, p)) * |(P t).det|) =ᶠ[𝓝 0] fun _ ↦ ρ p := by
    filter_upwards [hP, hpres] with t ht ht'
    rw [ht]
    exact ht'
  have hzero := hres.unique ((hasDerivAt_const (0 : ℝ) (ρ p)).congr_of_eventuallyEq hconst)
  simpa only [comp_apply, hq₀, hdet₀, abs_one, mul_one, τ] using hzero

end Langlands.Analysis
