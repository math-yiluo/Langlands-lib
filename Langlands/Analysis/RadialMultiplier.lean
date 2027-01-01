import Langlands.Analysis.RadialCutoff

/-! # Scalar multipliers for the shifted radial Laplacian -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Filter
open scoped Topology ContDiff
namespace Langlands.Analysis

/-- The smooth scalar factor used in `radialCutoff`. -/
def radialMask (u : ℝ) : ℂ := Real.smoothTransition (2 - u)

/-- The action of `q - (d/du)²` after conjugating by `exp(t u)`. -/
def radialMultiplier (q : ℝ) (t : ℂ) (g : ℝ → ℂ) (u : ℝ) : ℂ :=
  ((q : ℂ) - t ^ 2) * g u - 2 * t * deriv g u - deriv (deriv g) u

theorem radialMask.smooth : ContDiff ℝ ∞ radialMask :=
  Complex.ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

theorem radialMask.one {u : ℝ} (hu : u ≤ 1) : radialMask u = 1 := by
  rw [radialMask, Real.smoothTransition.one_of_one_le (by linarith), Complex.ofReal_one]

theorem radialMask.zero {u : ℝ} (hu : 2 ≤ u) : radialMask u = 0 := by
  rw [radialMask, Real.smoothTransition.zero_of_nonpos (by linarith), Complex.ofReal_zero]

namespace radialMultiplier
variable (q : ℝ) (t : ℂ) {g : ℝ → ℂ}

theorem smooth (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (radialMultiplier q t g) := by
  have hd := (contDiff_infty_iff_deriv.mp hg).2
  exact ((contDiff_const.mul hg).sub (contDiff_const.mul hd)).sub
    (contDiff_infty_iff_deriv.mp hd).2

theorem of_constant {u : ℝ} {c : ℂ} (hg : g =ᶠ[𝓝 u] fun _ => c) :
    radialMultiplier q t g u = ((q : ℂ) - t ^ 2) * c := by
  rw [radialMultiplier, hg.eq_of_nhds, hg.deriv_eq, hg.deriv.deriv_eq]
  simp

theorem mask_initial {u : ℝ} (hu : u < 1) :
    radialMultiplier q t radialMask u = (q : ℂ) - t ^ 2 := by
  have h : radialMask =ᶠ[𝓝 u] fun _ => (1 : ℂ) := by
    filter_upwards [gt_mem_nhds hu] with r hr using radialMask.one hr.le
  rw [of_constant q t h, mul_one]

theorem mask_final {u : ℝ} (hu : 2 < u) : radialMultiplier q t radialMask u = 0 := by
  have h : radialMask =ᶠ[𝓝 u] fun _ => (0 : ℂ) := by
    filter_upwards [lt_mem_nhds hu] with r hr using radialMask.zero hr.le
  rw [of_constant q t h, mul_zero]


variable {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℂ B]

/-- Radial differentiation acts on the scalar multiplier even for profiles
with values in an arbitrary complex inner product space. -/
theorem image (hg : ContDiff ℝ ∞ g) (b : B) (u : ℝ) :
    radialImage q (fun r : ℝ => g r • Complex.exp (t * r) • b) u =
      radialMultiplier q t g u • Complex.exp (t * u) • b := by
  let d (r : ℝ) := deriv g r + t * g r
  have h := contDiff_infty_iff_deriv.mp hg
  have hd := (contDiff_infty_iff_deriv.mp h.2).1
  have hd' : Differentiable ℝ d := hd.add (differentiable_const t |>.mul h.1)
  have h1 (v : ℝ → ℂ) (hv : Differentiable ℝ v) :
      deriv (fun r : ℝ => v r • Complex.exp (t * r) • b) =
        fun r : ℝ => (deriv v r + t * v r) • Complex.exp (t * r) • b := by
    funext r
    have he := ((hv r).hasDerivAt.mul (((hasDerivAt_id' r).ofReal_comp.const_mul t).cexp))
    simp only [smul_smul]
    refine (he.smul_const b).deriv.trans ?_
    rw [Complex.ofReal_one]
    congr 1
    ring
  have h2 : deriv d u = deriv (deriv g) u + t * deriv g u :=
    ((hd u).hasDerivAt.add ((h.1 u).hasDerivAt.const_mul t)).deriv
  rw [radialImage, h1 g h.1]
  change (q : ℂ) • (g u • Complex.exp (t * u) • b) -
    deriv (fun r : ℝ => d r • Complex.exp (t * r) • b) u = _
  rw [h1 d hd']
  dsimp only
  rw [h2]
  simp only [d, radialMultiplier, smul_smul, ← sub_smul]
  congr 1
  ring

theorem cutoff_image (b : B) (u : ℝ) :
    radialImage q (radialCutoff t b) u =
      radialMultiplier q t radialMask u • Complex.exp (t * u) • b :=
  image q t radialMask.smooth b u

end radialMultiplier
end Langlands.Analysis
