import Langlands.Representation.RealReductive.CartanTubeGeometry
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # A moving cutoff for the Cartan radius -/

noncomputable section

open scoped ContDiff InnerProductSpace Manifold Topology

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup.CasimirForm

open Langlands.LinearLieGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G} (B : R.CasimirForm)

local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace

/-- The exterior cutoff with boundary at smoothed radius `r + t`. -/
def waveCutoff (ε r t : ℝ) (g : G) : ℝ :=
  Real.smoothTransition (B.smoothedCartanRadius ε g - r - t)

/-- The nonnegative slope of the exterior cutoff. -/
def waveCutoffSlope (ε r t : ℝ) (g : G) : ℝ :=
  deriv Real.smoothTransition (B.smoothedCartanRadius ε g - r - t)

theorem waveCutoff_nonneg (ε r t : ℝ) (g : G) : 0 ≤ B.waveCutoff ε r t g :=
  Real.smoothTransition.nonneg _

theorem waveCutoff_le_one (ε r t : ℝ) (g : G) : B.waveCutoff ε r t g ≤ 1 :=
  Real.smoothTransition.le_one _

theorem waveCutoff_zero_iff (ε r t : ℝ) (g : G) :
    B.waveCutoff ε r t g = 0 ↔ B.smoothedCartanRadius ε g ≤ r + t := by
  rw [waveCutoff, Real.smoothTransition.zero_iff_nonpos, sub_nonpos, sub_le_iff_le_add]
  rw [add_comm]

theorem waveCutoff_zero_on_cartanTube {ε r : ℝ} (hε : 0 ≤ ε) (hr : 0 ≤ r)
    {g : G} (hg : g ∈ R.cartanTube B r) : B.waveCutoff ε (r + ε) 0 g = 0 := by
  rw [B.waveCutoff_zero_iff, add_zero]
  exact (B.smoothedCartanRadius_le_cartanRadius_add hε g).trans
    (add_le_add_left ((B.mem_cartanTube_iff_cartanRadius_le g hr).1 hg) ε)

/-- A point outside the exact cone has positive cutoff for some positive smoothing radius. -/
theorem exists_waveCutoff_pos_of_cartanRadius_lt {r t : ℝ} {g : G}
    (hg : r + t < B.cartanRadius g) :
    ∃ ε > 0, 0 < B.waveCutoff ε (r + ε) t g := by
  refine ⟨(B.cartanRadius g - (r + t)) / 2, by linarith, ?_⟩
  apply lt_of_le_of_ne (B.waveCutoff_nonneg _ _ _ _)
  intro heq
  have h := (B.waveCutoff_zero_iff _ _ _ _).1 heq.symm
  have hrad := B.cartanRadius_le_smoothedCartanRadius ((B.cartanRadius g - (r + t)) / 2) g
  linarith

theorem waveCutoffSlope_nonneg (ε r t : ℝ) (g : G) : 0 ≤ B.waveCutoffSlope ε r t g :=
  Real.smoothTransition.monotone.deriv_nonneg

theorem contMDiff_waveCutoff {ε : ℝ} (hε : 0 < ε) (r t : ℝ) :
    ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℝ) ∞ (B.waveCutoff ε r t) :=
  Real.smoothTransition.contDiff.contMDiff.comp
    (((B.contMDiff_smoothedCartanRadius hε).sub contMDiff_const).sub contMDiff_const)

theorem waveCutoff_mul_compact (ε r t : ℝ) (g : G) (k : R.maximalCompact) :
    B.waveCutoff ε r t (g * (k : G)) = B.waveCutoff ε r t g := by
  simp only [waveCutoff, smoothedCartanRadius, B.cartanRadiusSq_mul_compact]

theorem hasDerivAt_waveCutoff_time (ε r t : ℝ) (g : G) :
    HasDerivAt (fun s => B.waveCutoff ε r s g) (-B.waveCutoffSlope ε r t g) t := by
  have h := ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
    (B.smoothedCartanRadius ε g - r - t)).hasDerivAt
  simpa only [waveCutoff, waveCutoffSlope, Function.comp_def, id_eq, zero_sub, mul_neg_one] using
    h.comp t ((hasDerivAt_const t (B.smoothedCartanRadius ε g - r)).sub (hasDerivAt_id t))

theorem hasDerivAt_waveCutoff_mul_exp {ε : ℝ} (hε : 0 < ε) (r t : ℝ) (g : G)
    (Y : R.lieAlgebra) :
    HasDerivAt (fun s : ℝ => B.waveCutoff ε r t (g * R.exp (s • Y)))
      (B.waveCutoffSlope ε r t g *
        deriv (fun s : ℝ => B.smoothedCartanRadius ε (g * R.exp (s • Y))) 0) 0 := by
  have hd := B.hasDerivAt_smoothedCartanRadius_mul_exp hε g Y
  have h := ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
    (B.smoothedCartanRadius ε (g * R.exp ((0 : ℝ) • Y)) - r - t)).hasDerivAt
  simpa only [waveCutoff, waveCutoffSlope, Function.comp_def, zero_smul, R.exp_zero,
    mul_one, hd.deriv] using
    h.comp 0 ((hd.sub_const r).sub_const t)

theorem deriv_waveCutoff_mul_exp_compact {ε : ℝ} (hε : 0 < ε) (r t : ℝ) (g : G)
    (Y : R.realKAlgebra) :
    deriv (fun s : ℝ => B.waveCutoff ε r t (g * R.exp (s • (Y : R.lieAlgebra)))) 0 = 0 := by
  rw [(B.hasDerivAt_waveCutoff_mul_exp hε r t g _).deriv,
    B.deriv_smoothedCartanRadius_mul_exp_compact hε g Y, mul_zero]

private theorem abs_flux_le {ι : Type*} [Fintype ι] (d : ι → ℝ)
    (hd : ∑ i, d i ^ 2 ≤ 1) (v : ℂ) (w : ι → ℂ) :
    |2 * ∑ i, d i * ⟪w i, v⟫_ℝ| ≤ ‖v‖ ^ 2 + ∑ i, ‖w i‖ ^ 2 := by
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    2 * |∑ i, d i * ⟪w i, v⟫_ℝ| ≤ 2 * ∑ i, |d i * ⟪w i, v⟫_ℝ| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
    _ ≤ ∑ i, ((d i * ‖v‖) ^ 2 + ‖w i‖ ^ 2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      calc
        2 * (|d i| * |⟪w i, v⟫_ℝ|) ≤ 2 * (|d i| * (‖w i‖ * ‖v‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)) (by norm_num)
        _ = 2 * (|d i| * ‖v‖) * ‖w i‖ := by ring
        _ ≤ (d i * ‖v‖) ^ 2 + ‖w i‖ ^ 2 := by
          simpa only [mul_pow, sq_abs] using two_mul_le_add_sq (|d i| * ‖v‖) ‖w i‖
    _ = (∑ i, d i ^ 2) * ‖v‖ ^ 2 + ∑ i, ‖w i‖ ^ 2 := by
      rw [Finset.sum_add_distrib, Finset.sum_mul]
      simp only [mul_pow]
    _ ≤ _ := by
      simpa only [one_mul] using
        add_le_add_left (mul_le_mul_of_nonneg_right hd (sq_nonneg ‖v‖)) (∑ i, ‖w i‖ ^ 2)

/-- The flux through the moving cutoff is bounded by the energy density times its slope. -/
theorem abs_waveCutoff_horizontal_flux_le {ε : ℝ} (hε : 0 < ε) (r t : ℝ) (g : G)
    (v : ℂ) (w : Fin (Module.finrank ℝ B.horizontalSubspace) → ℂ) :
    |2 * ∑ i, deriv (fun s : ℝ => B.waveCutoff ε r t
      (g * R.exp (s • (B.horizontalBasis i : R.lieAlgebra)))) 0 * ⟪w i, v⟫_ℝ| ≤
      B.waveCutoffSlope ε r t g * (‖v‖ ^ 2 + ∑ i, ‖w i‖ ^ 2) := by
  let d := fun i => deriv (fun s : ℝ => B.smoothedCartanRadius ε
    (g * R.exp (s • (B.horizontalBasis i : R.lieAlgebra)))) 0
  let k := B.waveCutoffSlope ε r t g
  have hk : 0 ≤ k := B.waveCutoffSlope_nonneg _ _ _ _
  simp_rw [(B.hasDerivAt_waveCutoff_mul_exp hε r t g _).deriv]
  change |2 * ∑ i, (k * d i) * ⟪w i, v⟫_ℝ| ≤ _
  simp_rw [mul_assoc k, ← Finset.mul_sum]
  rw [mul_left_comm 2, abs_mul, abs_of_nonneg hk]
  exact mul_le_mul_of_nonneg_left
    (abs_flux_le d (B.sum_sq_deriv_smoothedCartanRadius_mul_exp_horizontalBasis_le_one hε g) v w) hk

end Langlands.RealReductive.RealReductiveGroup.CasimirForm
