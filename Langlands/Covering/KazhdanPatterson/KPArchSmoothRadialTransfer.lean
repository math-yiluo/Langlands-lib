import Langlands.Covering.KazhdanPatterson.KPArchGramLift
import Langlands.Covering.KazhdanPatterson.KPArchRootGap

/-! # Smoothness of radial transfer on spherical tests -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open scoped Classical ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.KazhdanPatterson.KPArchRadial

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
local notation "M" => Matrix (Fin 2) (Fin 2) 𝕜
local notation "G" => (Matrix (Fin 2) (Fin 2) 𝕜)ˣ
local notation "U" => Matrix.unitaryGroup (Fin 2) 𝕜
open Real Set

theorem smooth_log_radius : ContMDiff 𝓘(ℝ, M) 𝓘(ℝ, ℝ) ∞ (fun g : G => log (radius g)) := by
  intro g
  have hn := Matrix.GeneralLinearGroup.det_ne_zero g
  have hd : ContDiffAt ℝ ∞ (fun x : M => log (√‖x.det‖)) g.val :=
    ((contDiff_det.contDiffAt.norm 𝕜 hn).sqrt (norm_ne_zero_iff.mpr hn)).log (radius_pos g).ne'
  exact hd.contMDiffAt.comp g (Units.contMDiff_val g)

theorem smooth_dilate {s : G → ℝ} {f : G → G}
    (hs : ContMDiff 𝓘(ℝ, M) 𝓘(ℝ, ℝ) ∞ s) (hf : ContMDiff 𝓘(ℝ, M) 𝓘(ℝ, M) ∞ f) :
    ContMDiff 𝓘(ℝ, M) 𝓘(ℝ, M) ∞ (fun g => dilate (s g) (f g)) := by
  apply ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
  exact (Real.contDiff_exp.contMDiff.comp hs).smul (Units.contMDiff_val.comp hf)

/-- A smooth choice in the double coset obtained by dividing the logarithmic
central scale and Cartan distance by a positive integer. -/
def radialRoot (n : ℕ) (g : G) : G :=
  dilate ((n : ℝ)⁻¹ * log (radius g)) (gramLift (rootGapFactor n (excess (project g))) g)

theorem smooth_radialRoot (hn : 0 < n) :
    ContMDiff 𝓘(ℝ, M) 𝓘(ℝ, M) ∞ (radialRoot (𝕜 := 𝕜) n) := by
  apply smooth_dilate (contMDiff_const.mul smooth_log_radius)
  apply smooth_gramLift
  exact (contDiffOn_rootGapFactor hn).contMDiffOn.comp_contMDiff
    (smooth_excess.comp smooth_project) (fun g => excess_nonneg _ (norm_det_project g))

theorem radialRoot_eq_radialRep (hn : 0 < n) {f : G → ℂ}
    (hk : ∀ (k l : U) g, f (Unitary.toUnits k * g * Unitary.toUnits l) = f g) (g : G) :
    f (radialRoot n g) = f (radialRep (n : ℝ)⁻¹ g) := by
  rw [eq_profile hk (radialRoot n g), radialRoot, radius_dilate, project_dilate, project_gramLift,
    excess_gramLift, rootGapFactor_sq hn (excess_nonneg _ (norm_det_project g))]
  simp only [radius, det_gramLift, norm_one, sqrt_one, mul_one, log_exp, div_eq_inv_mul,
    profile, radialRep, distanceParam]

theorem smooth_comp_radialRep (hn : 0 < n) {f : G → ℂ}
    (hf : ContMDiff 𝓘(ℝ, M) 𝓘(ℝ, ℂ) ∞ f)
    (hk : ∀ (k l : U) g, f (Unitary.toUnits k * g * Unitary.toUnits l) = f g) :
    ContMDiff 𝓘(ℝ, M) 𝓘(ℝ, ℂ) ∞ (fun g => f (radialRep (n : ℝ)⁻¹ g)) := by
  simp_rw [← radialRoot_eq_radialRep hn hk]
  exact hf.comp (smooth_radialRoot hn)

theorem smooth_radialTransfer (hn : 0 < n) {f : G → ℂ}
    (hf : ContMDiff 𝓘(ℝ, M) 𝓘(ℝ, ℂ) ∞ f)
    (hk : ∀ (k l : U) g, f (Unitary.toUnits k * g * Unitary.toUnits l) = f g) :
    ContMDiff 𝓘(ℝ, M) 𝓘(ℝ, ℂ) ∞ (radialTransfer n f) := by
  have hw := (contDiffOn_powerJac_root n hn).inv (fun _ _ => (powerJac_pos hn _).ne')
  exact (hw.contMDiffOn.comp_contMDiff (smooth_excess.comp smooth_project)
    (fun g => excess_nonneg _ (norm_det_project g))).smul (smooth_comp_radialRep hn hf hk)

end Langlands.KazhdanPatterson.KPArchRadial
