import Langlands.Representation.RealReductive.CompactDistributionDerivative

noncomputable section

open Langlands.LinearLieGroup MeasureTheory
open scoped ContDiff InnerProductSpace

set_option autoImplicit false
namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G}

local notation "K" => R.maximalCompact
local notation "D" => R.smoothTestFunctions
local notation "T" => Module.End ℂ D
local notation "τ" => R.rightTranslateTest

theorem exists_fg_jointOperatorOrbit (a : R.kFiniteDistributionAlgebra) :
    ∃ W : Submodule ℂ T, W.FG ∧ ∀ k l : K, τ k * (a : T) * τ l ∈ W := by
  obtain ⟨s, hs⟩ := (R.hasFiniteOperatorOrbits_of_mem a.property).right
  let W := ⨆ b ∈ s, R.leftOperatorOrbitSpan b
  refine ⟨W, Submodule.fg_biSup s _ (fun b hb => (R.hasFiniteOperatorOrbits_of_mem
    (R.mem_distribution_of_mem_rightOperatorOrbitSpan a.property ?_)).left), ?_⟩
  · rw [← hs]
    exact Submodule.subset_span hb
  intro k l
  have h : R.rightOperatorOrbitSpan (a : T) ≤ W.comap (LinearMap.mulLeft ℂ (τ k)) := by
    rw [← hs]
    refine Submodule.span_le.mpr fun b hb => ?_
    exact (le_iSup₂ (f := fun b (_ : b ∈ s) => R.leftOperatorOrbitSpan b) b hb)
      (Submodule.subset_span ⟨k, rfl⟩)
  rw [mul_assoc]
  exact h (Submodule.subset_span ⟨l, rfl⟩)

theorem leftDistributionConvolutionTest_mem_of_compact_commute (a : R.kFiniteDistributionAlgebra)
    (f : D) (hf : ∀ (k : K) (x : G), (f : G → ℂ) (k * x) = (f : G → ℂ) (x * k)) :
    (R.leftDistributionConvolutionTest f a : G → ℂ) ∈ R.biKFiniteTestFunctions := by
  obtain ⟨W, hW, hw⟩ := exists_fg_jointOperatorOrbit a
  let L : T →ₗ[ℂ] (G → ℂ) := (D).subtype.comp (R.invertSmoothTest.toLinearMap.comp
    (LinearMap.applyₗ (R := ℂ) (R.invertSmoothTest f)))
  refine ⟨(R.leftDistributionConvolutionTest f a).property, W.map L, hW.map L, ?_⟩
  rintro ⟨k,l⟩
  refine ⟨_, hw k⁻¹ l⁻¹, ?_⟩
  have he : τ (l⁻¹ : K) (R.invertSmoothTest f) = R.leftTranslateSmoothTest l (R.invertSmoothTest f) := by
    refine Subtype.ext (funext fun x => ?_)
    simp only [rightTranslateTest_apply, leftTranslateSmoothTest_apply, invertSmoothTest_apply,
      mul_inv_rev, Subgroup.coe_inv, inv_inv, hf]
  have ha := DFunLike.congr_fun (R.kFiniteDistribution_commute_leftTranslateSmoothTest a l).eq
    (R.invertSmoothTest f)
  change (a : T) (R.leftTranslateSmoothTest l (R.invertSmoothTest f)) =
    R.leftTranslateSmoothTest l ((a : T) (R.invertSmoothTest f)) at ha
  funext x
  change (τ (k⁻¹ : K) ((a : T) (τ (l⁻¹ : K) (R.invertSmoothTest f))) : G → ℂ) x⁻¹ =
    ((a : T) (R.invertSmoothTest f) : G → ℂ) ((k : G) * x * l)⁻¹
  rw [he, ha]
  simp only [rightTranslateTest_apply, leftTranslateSmoothTest_apply, Subgroup.coe_inv,
    mul_inv_rev, mul_assoc]

namespace CasimirForm
variable (B : R.CasimirForm) [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
  [μ.IsHaarMeasure] [μ.Regular] [μ.IsMulRightInvariant] [μ.IsInvInvariant]

local notation "j" => R.smoothTestToL2 μ

theorem cartanWaveKernel_compact_commute (b : ℝ) {p : ℝ → ℂ} (hp : ContDiff ℝ ∞ p)
    (hc : HasCompactSupport p) (k : K) (x : G) :
    (B.cartanWaveKernel μ b p hp hc : G → ℂ) (k * x) =
    (B.cartanWaveKernel μ b p hp hc : G → ℂ) (x * k) := by
  let f := B.cartanWaveKernel μ b p hp hc
  let u := R.leftTranslateSmoothTest (k : G)⁻¹ f
  let v := τ k f
  suffices h : u = v by
    simpa only [u, v, leftTranslateSmoothTest_apply, rightTranslateTest_apply, inv_inv] using
      congrFun (congrArg Subtype.val h) x
  apply R.smoothTestToL2_injective μ
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℂ), ← map_sub, map_sub, inner_sub_right, sub_eq_zero]
  let q := R.conjugateSmoothTest (u - v)
  change ⟪j u - j v, j u⟫_ℂ = ⟪j u - j v, j v⟫_ℂ
  rw [← map_sub, R.inner_smoothTestToL2, R.inner_smoothTestToL2]
  change (∫ g, (u : G → ℂ) g * (q : G → ℂ) g ∂μ) = ∫ g, (v : G → ℂ) g * (q : G → ℂ) g ∂μ
  rw [← integral_mul_left_eq_self _ (k : G)⁻¹, ← integral_mul_right_eq_self
    (fun g => (v : G → ℂ) g * (q : G → ℂ) g) (k : G)⁻¹]
  simp only [u, v, leftTranslateSmoothTest_apply, rightTranslateTest_apply, inv_inv,
    mul_inv_cancel_left, inv_mul_cancel_right]
  change (∫ g, (f : G → ℂ) g * (R.leftTranslateSmoothTest k q : G → ℂ) g ∂μ) =
    ∫ g, (f : G → ℂ) g * (τ (k⁻¹ : K) q : G → ℂ) g ∂μ
  rw [B.integral_cartanWaveKernel_mul_smoothTest μ b hp hc,
    B.integral_cartanWaveKernel_mul_smoothTest μ b hp hc,
    B.cartanTestWaveAverageOnTests_leftTranslate, B.cartanTestWaveAverageOnTests_rightCompact]
  simp

theorem leftDistributionConvolutionTest_cartanWaveKernel_mem (b : ℝ) {p : ℝ → ℂ}
    (hp : ContDiff ℝ ∞ p) (hc : HasCompactSupport p) (a : R.kFiniteDistributionAlgebra) :
    (R.leftDistributionConvolutionTest (B.cartanWaveKernel μ b p hp hc) a : G → ℂ) ∈
      R.biKFiniteTestFunctions :=
  leftDistributionConvolutionTest_mem_of_compact_commute a _
    (B.cartanWaveKernel_compact_commute μ b hp hc)

/-- Convolution with the shifted wave kernel, with values in the bi-`K`-finite tests. -/
def shiftedWaveConvolution (lam : ℝ) (α : CasimirMultiplier) :
    R.kFiniteDistributionAlgebra →ₗ[ℂ] R.biKFiniteTestFunctions :=
  ((D).subtype.comp (R.leftDistributionConvolutionTest (B.cartanWaveKernel μ (1 - 2 * lam)
    α.profile α.contDiff_profile α.hasCompactSupport_profile))).codRestrict _
    (B.leftDistributionConvolutionTest_cartanWaveKernel_mem μ (1 - 2 * lam)
      α.contDiff_profile α.hasCompactSupport_profile)

theorem tsupport_shiftedWaveConvolution_subset (lam : ℝ) (α : CasimirMultiplier)
    (a : R.kFiniteDistributionAlgebra) :
    tsupport (B.shiftedWaveConvolution μ lam α a : G → ℂ) ⊆ R.cartanTube B α.radius :=
  B.tsupport_leftDistributionConvolutionTest_cartanWaveKernel_subset μ (1 - 2 * lam)
    α.contDiff_profile α.hasCompactSupport_profile α.radius_nonneg
    (fun _ ht => α.abs_le_radius_of_profile_ne_zero ht) a

theorem integral_shiftedWaveConvolution_mul {N : ℕ} {Y : Module.Basis (Fin N) ℝ R.lieAlgebra}
    {s : Fin N → ℝ} (hY : B.IsAdaptedBasis Y s) (α : CasimirMultiplier)
    (a : R.kFiniteDistributionAlgebra) {lam : ℝ}
    (ha : (a : T) * B.compactCasimirTestAction = (lam : ℂ) • (a : T))
    (q : D) (z : ℂ) (hq : Set.EqOn (R.envelopingTestAction (R.casimir Y s) q : G → ℂ)
      ((z • q : D) : G → ℂ) (R.cartanTube B (1 + (α.radius + 1)))) :
    (∫ g, (B.shiftedWaveConvolution μ lam α a : G → ℂ) g * (q : G → ℂ) g ∂μ) =
      α.transform z * ((a : T) q : G → ℂ) 1 :=
  (B.integral_leftDistributionConvolutionTest_cartanWaveKernel_mul μ (1 - 2 * lam)
    α.contDiff_profile α.hasCompactSupport_profile a q).trans
    (B.distribution_at_one_wave_of_local_casimir μ hY α a ha q z hq)

end CasimirForm
end Langlands.RealReductive.RealReductiveGroup
