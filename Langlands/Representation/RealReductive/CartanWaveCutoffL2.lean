import Langlands.Analysis.BoundedProfileTranslate
import Langlands.Analysis.BoundedRealMulL2
import Langlands.Representation.RealReductive.CartanWaveCutoff

/-! # The moving Cartan cutoff on `L²` -/

noncomputable section

open Filter Langlands.Analysis MeasureTheory
open scoped BoundedContinuousFunction ContDiff ENNReal InnerProductSpace Manifold

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup.CasimirForm

open Langlands.LinearLieGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G} (B : R.CasimirForm)

private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace

/-- Indices for the horizontal and compact orthonormal bases in the sum of squares. -/
abbrev SumOfSquaresIndex :=
  Fin (Module.finrank ℝ B.horizontalSubspace) ⊕ Fin (Module.finrank ℝ R.realKAlgebra)

/-- The left invariant directions in the sum of squares. -/
def sumOfSquaresDirection : B.SumOfSquaresIndex → R.lieAlgebra :=
  Sum.elim (fun i => (B.horizontalBasis i : R.lieAlgebra))
    (fun i => (B.compactBasis i : R.lieAlgebra))

private def cutoffDisplacement {ε : ℝ} (hε : 0 < ε) (r : ℝ) : C(G, ℝ) :=
  ⟨fun g => B.smoothedCartanRadius ε g - r,
    (B.contMDiff_smoothedCartanRadius hε).continuous.sub continuous_const⟩

/-- The moving exterior cutoff as a bounded continuous weight. -/
def boundedWaveCutoff {ε : ℝ} (hε : 0 < ε) (r t : ℝ) : G →ᵇ ℝ :=
  translateProfile smoothTransitionProfile (B.cutoffDisplacement hε r) t

/-- The nonnegative slope of the moving exterior cutoff as a bounded continuous weight. -/
def boundedWaveCutoffSlope {ε : ℝ} (hε : 0 < ε) (r t : ℝ) : G →ᵇ ℝ :=
  translateProfile smoothTransitionSlopeProfile (B.cutoffDisplacement hε r) t

@[simp] theorem boundedWaveCutoff_apply {ε : ℝ} (hε : 0 < ε) (r t : ℝ) (g : G) :
    B.boundedWaveCutoff hε r t g = B.waveCutoff ε r t g :=
  rfl

@[simp] theorem boundedWaveCutoffSlope_apply {ε : ℝ} (hε : 0 < ε) (r t : ℝ) (g : G) :
    B.boundedWaveCutoffSlope hε r t g = B.waveCutoffSlope ε r t g :=
  rfl

local notation "P" => Submodule.projectionOnto _ _ R.isCompl_realKAlgebra_pSpace.symm

private theorem continuous_radiusDerivative {ε : ℝ} (hε : 0 < ε) (Y : R.lieAlgebra) :
    Continuous (fun g : G =>
      deriv (fun s : ℝ => B.smoothedCartanRadius ε (g * R.exp (s • Y))) 0) := by
  simp_rw [(B.hasDerivAt_smoothedCartanRadius_mul_exp hε _ Y).deriv]
  have hX : Continuous (fun g : G => (R.cartanPFactor g : R.lieAlgebra)) :=
    R.pSpace.subtypeL.continuous.comp R.contMDiff_cartanPFactor.continuous
  exact (((B.form.flip (P Y : R.lieAlgebra)).toContinuousLinearMap.continuous.comp hX).div
    (B.contMDiff_smoothedCartanRadius hε).continuous
    fun g => (B.smoothedCartanRadius_pos hε g).ne')

private def boundedRadiusDerivative {ε : ℝ} (hε : 0 < ε)
    (i : Fin (Module.finrank ℝ B.horizontalSubspace)) : G →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun g => deriv (fun s : ℝ => B.smoothedCartanRadius ε
      (g * R.exp (s • (B.horizontalBasis i : R.lieAlgebra)))) 0)
    (B.continuous_radiusDerivative hε _) 1 fun g => by
      have h := Finset.single_le_sum
        (f := fun j => (deriv (fun s : ℝ => B.smoothedCartanRadius ε
          (g * R.exp (s • (B.horizontalBasis j : R.lieAlgebra)))) 0) ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      have h' := h.trans (B.sum_sq_deriv_smoothedCartanRadius_mul_exp_horizontalBasis_le_one hε g)
      rw [Real.norm_eq_abs]
      exact (abs_le.2 ⟨by nlinarith, by nlinarith⟩)

/-- The directional derivative of the moving cutoff along a sum-of-squares field. -/
def boundedWaveCutoffDerivative {ε : ℝ} (hε : 0 < ε) (r t : ℝ)
    (i : B.SumOfSquaresIndex) : G →ᵇ ℝ :=
  Sum.elim (fun j => B.boundedWaveCutoffSlope hε r t * B.boundedRadiusDerivative hε j)
    (fun _ => 0) i

theorem boundedWaveCutoffDerivative_apply {ε : ℝ} (hε : 0 < ε) (r t : ℝ)
    (i : B.SumOfSquaresIndex) (g : G) :
    B.boundedWaveCutoffDerivative hε r t i g =
      deriv (fun s : ℝ => B.waveCutoff ε r t (g * R.exp (s • B.sumOfSquaresDirection i))) 0 := by
  cases i with
  | inl i =>
    exact (B.hasDerivAt_waveCutoff_mul_exp hε r t g (B.horizontalBasis i)).deriv.symm
  | inr i =>
    exact (B.deriv_waveCutoff_mul_exp_compact hε r t g (B.compactBasis i)).symm

private theorem abs_waveCutoffFlux_pointwise {ε : ℝ} (hε : 0 < ε) (r t : ℝ) (g : G)
    (v : ℂ) (w : B.SumOfSquaresIndex → ℂ) :
    |2 * ∑ i, B.boundedWaveCutoffDerivative hε r t i g * RCLike.re ⟪v, w i⟫_ℂ| ≤
      B.boundedWaveCutoffSlope hε r t g * ‖v‖ ^ 2 +
        ∑ i, B.boundedWaveCutoffSlope hε r t g * ‖w i‖ ^ 2 := by
  have hinner (x y : ℂ) : RCLike.re ⟪x, y⟫_ℂ = ⟪y, x⟫_ℝ := by
    rw [real_inner_comm, real_inner_eq_re_inner ℂ]
  have hcompact (i : Fin (Module.finrank ℝ R.realKAlgebra)) :
      B.boundedWaveCutoffDerivative hε r t (.inr i) g = 0 := rfl
  simp only [Fintype.sum_sum_type, hcompact, zero_mul, Finset.sum_const_zero, add_zero, hinner,
    B.boundedWaveCutoffDerivative_apply hε r t (.inl _), sumOfSquaresDirection, Sum.elim_inl,
    boundedWaveCutoffSlope_apply, ← Finset.mul_sum]
  refine (B.abs_waveCutoff_horizontal_flux_le hε r t g v (fun i => w (.inl i))).trans ?_
  rw [mul_add]
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    (B.waveCutoffSlope_nonneg ε r t g)) _

variable [MeasurableSpace G] [OpensMeasurableSpace G] (μ : Measure G)

theorem hasDerivAt_boundedRealMulL2_waveCutoff {ε : ℝ} (hε : 0 < ε) (r t : ℝ) :
    HasDerivAt (fun s => boundedRealMulL2 (E := ℂ) μ (B.boundedWaveCutoff hε r s))
      (-boundedRealMulL2 (E := ℂ) μ (B.boundedWaveCutoffSlope hε r t)) t := by
  simpa only [boundedWaveCutoff, boundedWaveCutoffSlope, map_neg, Function.comp_def] using
    (boundedRealMulL2 (E := ℂ) μ).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_smoothTransitionTranslate (B.cutoffDisplacement hε r) t)

/-- The absolute cutoff flux on `L²` is bounded by the velocity and derivative energies
weighted by the cutoff slope. -/
theorem abs_boundedRealMulL2_waveCutoffFlux_le {ε : ℝ} (hε : 0 < ε) (r t : ℝ)
    (v : Lp ℂ 2 μ) (w : B.SumOfSquaresIndex → Lp ℂ 2 μ) :
    |2 * ∑ i, RCLike.re ⟪boundedRealMulL2 μ (B.boundedWaveCutoffDerivative hε r t i) v,
        w i⟫_ℂ| ≤
      (boundedRealMulL2 μ (B.boundedWaveCutoffSlope hε r t)).reApplyInnerSelf v +
        ∑ i, (boundedRealMulL2 μ (B.boundedWaveCutoffSlope hε r t)).reApplyInnerSelf (w i) := by
  classical
  let c := B.boundedWaveCutoffDerivative hε r t
  let k := B.boundedWaveCutoffSlope hε r t
  let flux (g : G) := 2 * ∑ i, c i g * RCLike.re ⟪v g, w i g⟫_ℂ
  have hc (i : B.SumOfSquaresIndex) :=
    integrable_boundedRealMulL2_inner μ (c i) v (w i)
  have hk (u : Lp ℂ 2 μ) : Integrable (fun g => k g * ‖u g‖ ^ 2) μ := by
    simpa only [← norm_sq_eq_re_inner] using integrable_boundedRealMulL2_inner μ k u u
  have hf : Integrable flux μ :=
    (integrable_finsetSum _ (fun i _ => hc i)).const_mul 2
  calc
    _ = |∫ g, flux g ∂μ| := by
      simp only [re_inner_boundedRealMulL2, flux, integral_const_mul]
      exact congrArg (fun z : ℝ => |2 * z|)
        (integral_finsetSum (f := fun i g => c i g * RCLike.re ⟪v g, w i g⟫_ℂ)
          _ (fun i _ => hc i)).symm
    _ ≤ ∫ g, |flux g| ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm flux
    _ ≤ ∫ g, (k g * ‖v g‖ ^ 2 + ∑ i, k g * ‖w i g‖ ^ 2) ∂μ :=
      integral_mono hf.abs ((hk v).add (integrable_finsetSum _ (fun i _ => hk (w i))))
        (fun g => B.abs_waveCutoffFlux_pointwise hε r t g (v g) (fun i => w i g))
    _ = _ := by
      simp only [reApplyInnerSelf_boundedRealMulL2]
      rw [integral_add (hk v) (integrable_finsetSum _ (fun i _ => hk (w i))),
        integral_finsetSum (f := fun i g => k g * ‖w i g‖ ^ 2) _ (fun i _ => hk (w i))]

end Langlands.RealReductive.RealReductiveGroup.CasimirForm
