import Langlands.Representation.RealReductive.CartanWaveKernel
import Langlands.Representation.RealReductive.KFiniteDistributionIntegralExchange

/-!
# Convolution of a Cartan wave kernel with a compactly supported distribution

Inversion identifies left convolution of a distribution with a test
function with the operator of that distribution applied to the
inverted test function.
-/

noncomputable section

open Function Langlands.LinearLieGroup MeasureTheory Set
open scoped ContDiff ENNReal Manifold Pointwise TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G)

private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞

local notation "I" => 𝓘(ℝ, R.lieAlgebra)
local notation "D₀" => R.smoothTestFunctions
local notation "U" => UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra
local notation "T" => Module.End ℂ D₀
local notation "τ" x => LinearEquiv.toLinearMap (R.leftTranslateSmoothTest x)
local notation "gen" => (UniversalEnvelopingAlgebra.ι ℂ (L := R.complexLieAlgebra))

theorem envelopingTestAction_commute_leftTranslateSmoothTest (u : U) (x : G) :
    Commute (R.envelopingTestAction u) (τ x) := by
  have hu : u ∈ Algebra.adjoin ℂ (range (gen : R.complexLieAlgebra → U)) := by
    rw [Langlands.Algebra.LieCasimir.enveloping_adjoin_range]
    trivial
  induction hu using Algebra.adjoin_induction with
  | mem u hu =>
    obtain ⟨Z, rfl⟩ := hu
    induction Z using TensorProduct.inductionOn with
    | tmul c Y =>
      have hY : Commute (R.invariantTestDerivative Y) (τ x) :=
        LinearMap.ext (R.invariantTestDerivative_leftTranslateSmoothTest Y x)
      have hc : c ⊗ₜ[ℝ] Y = c • ((1 : ℂ) ⊗ₜ[ℝ] Y) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hc, map_smul, map_smul]
      exact hY.smul_left c
    | add Y Z hY hZ => rw [map_add, map_add]; exact hY.add_left hZ
  | algebraMap c =>
    rw [AlgHom.commutes]
    exact Algebra.commutes _ _
  | add u v _ _ hu hv => rw [map_add]; exact hu.add_left hv
  | mul u v _ _ hu hv => rw [map_mul]; exact hu.mul_left hv

theorem densityOperator_commute_leftTranslateSmoothTest (h : G → ℂ)
    (hh : Continuous (fun k : R.maximalCompact => h k)) (x : G) :
    Commute (R.densityOperator h) (τ x) := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext y
  change (R.densityOperator h (R.leftTranslateSmoothTest x f) : G → ℂ) y =
    (R.leftTranslateSmoothTest x (R.densityOperator h f) : G → ℂ) y
  simp only [R.densityOperator_apply hh, R.leftTranslateSmoothTest_apply, mul_assoc]

private theorem transport_commute_leftTranslateSmoothTest (σ : R.SmoothKAutomorphism) (Q : T)
    (hQ : ∀ x : G, Commute Q (τ x)) (x : G) :
    Commute (σ.transport Q) (τ x) := by
  have hp (f : D₀) :
      σ.pullback (R.leftTranslateSmoothTest x f) =
        R.leftTranslateSmoothTest (σ.toMulEquiv.symm x) (σ.pullback f) := by
    apply Subtype.ext
    funext y
    change (f : G → ℂ) (x⁻¹ * σ.toMulEquiv y) =
      (f : G → ℂ) (σ.toMulEquiv ((σ.toMulEquiv.symm x)⁻¹ * y))
    rw [map_mul, map_inv, MulEquiv.apply_symm_apply]
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext y
  change (σ.transport Q (R.leftTranslateSmoothTest x f) : G → ℂ) y =
    (R.leftTranslateSmoothTest x (σ.transport Q f) : G → ℂ) y
  rw [σ.transport_apply_apply, hp, R.leftTranslateSmoothTest_apply, σ.transport_apply_apply]
  have he := DFunLike.congr_fun (hQ (σ.toMulEquiv.symm x)).eq (σ.pullback f)
  change Q (R.leftTranslateSmoothTest (σ.toMulEquiv.symm x) (σ.pullback f)) =
    R.leftTranslateSmoothTest (σ.toMulEquiv.symm x) (Q (σ.pullback f)) at he
  rw [he, R.leftTranslateSmoothTest_apply, map_mul, map_inv]

theorem kFiniteDistribution_commute_leftTranslateSmoothTest (a : R.kFiniteDistributionAlgebra)
    (x : G) : Commute (a : T) (τ x) := by
  obtain ⟨Q, hQ⟩ := a
  change Commute Q (τ x)
  induction hQ using NonUnitalAlgebra.adjoin_induction with
  | mem Q hQ =>
    obtain ⟨σ, u, h, hh, rfl⟩ := hQ
    exact R.transport_commute_leftTranslateSmoothTest σ _ (fun g =>
      (R.envelopingTestAction_commute_leftTranslateSmoothTest u g).mul_left
        (R.densityOperator_commute_leftTranslateSmoothTest h hh.1 g)) x
  | zero => exact Commute.zero_left _
  | add Q Q' _ _ hQ hQ' => exact hQ.add_left hQ'
  | mul Q Q' _ _ hQ hQ' => exact hQ.mul_left hQ'
  | smul c Q _ hQ => exact hQ.smul_left c

/-- Inversion on the smooth test functions. -/
def invertSmoothTest : D₀ ≃ₗ[ℂ] D₀ :=
  R.smoothTestPullback (Homeomorph.inv G) (contMDiff_inv I ∞) (contMDiff_inv I ∞)

@[simp] theorem invertSmoothTest_apply (f : D₀) (x : G) :
    (R.invertSmoothTest f : G → ℂ) x = (f : G → ℂ) x⁻¹ :=
  rfl

/-- Left convolution with a fixed test function as a linear map of
compactly supported `K`-finite distributions. -/
def leftDistributionConvolutionTest (f : D₀) : R.kFiniteDistributionAlgebra →ₗ[ℂ] D₀ where
  toFun a := R.invertSmoothTest ((a : T) (R.invertSmoothTest f))
  map_add' a b := by
    change R.invertSmoothTest ((a : T) (R.invertSmoothTest f) + (b : T) (R.invertSmoothTest f)) = _
    exact (R.invertSmoothTest).map_add _ _
  map_smul' c a := by
    change R.invertSmoothTest (c • (a : T) (R.invertSmoothTest f)) = _
    exact (R.invertSmoothTest).map_smul c _

theorem leftDistributionConvolutionTest_eq (f : D₀) (a : R.kFiniteDistributionAlgebra) :
    (R.leftDistributionConvolutionTest f a : G → ℂ) = R.leftConvolution a f := by
  funext x
  have hslice : (fun y => (f : G → ℂ) (y⁻¹ * x)) =
      (R.leftTranslateSmoothTest x (R.invertSmoothTest f) : G → ℂ) := by
    funext y
    rw [R.leftTranslateSmoothTest_apply, R.invertSmoothTest_apply, mul_inv_rev, inv_inv]
  rw [leftConvolution, hslice, R.distributionPairing_eq_testApply,
    R.testApply_of_mem _ (R.leftTranslateSmoothTest x (R.invertSmoothTest f)).property]
  have h := DFunLike.congr_fun (R.kFiniteDistribution_commute_leftTranslateSmoothTest a x).eq
    (R.invertSmoothTest f)
  change (a : T) (R.leftTranslateSmoothTest x (R.invertSmoothTest f)) =
    R.leftTranslateSmoothTest x ((a : T) (R.invertSmoothTest f)) at h
  rw [h, R.leftTranslateSmoothTest_apply, mul_one]
  rfl

theorem tsupport_invertSmoothTest (f : D₀) :
    tsupport (R.invertSmoothTest f : G → ℂ) = (fun g : G => g⁻¹) ⁻¹' tsupport (f : G → ℂ) :=
  tsupport_comp_eq_preimage (f : G → ℂ) (Homeomorph.inv G)

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]

theorem tsupport_leftDistributionConvolutionTest_subset (f : D₀) (a : R.kFiniteDistributionAlgebra) :
    tsupport (R.leftDistributionConvolutionTest f a : G → ℂ) ⊆
      (R.maximalCompact : Set G) * tsupport (f : G → ℂ) := by
  have hA := IsIntegralExchange.of_mem_kFiniteDistributionAlgebra (μ := (0 : Measure G)) a.property
  intro g hg
  change g ∈ tsupport (R.invertSmoothTest ((a : T) (R.invertSmoothTest f)) : G → ℂ) at hg
  rw [R.tsupport_invertSmoothTest] at hg
  obtain ⟨x, hx, k, hk, h⟩ := hA.tsupport_subset (R.invertSmoothTest f) hg
  rw [R.tsupport_invertSmoothTest] at hx
  exact ⟨k⁻¹, R.maximalCompact.inv_mem hk, x⁻¹, hx, by
    simpa only [mul_inv_rev, inv_inv] using congrArg Inv.inv h⟩

omit [MeasurableSpace G] [BorelSpace G] in
private theorem productTest_inv_mul (k f : D₀) :
    R.IsProductTest (fun p : G × G => (k : G → ℂ) (p.2⁻¹ * p.1) * (f : G → ℂ) p.1) := by
  let := R.t2Space
  let K := tsupport (k : G → ℂ)
  let F := tsupport (f : G → ℂ)
  have hK : IsCompact K := k.2.2
  have hF : IsCompact F := f.2.2
  have hm : ContDiff ℝ ∞ (fun z : ℂ × ℂ => z.1 * z.2) := contDiff_fst.mul contDiff_snd
  refine ⟨hm.contMDiff.comp ((contMDiff_prod_module_iff
    (fun p : G × G => ((k : G → ℂ) (p.2⁻¹ * p.1), (f : G → ℂ) p.1))).mpr
      ⟨k.2.1.comp (contMDiff_snd.inv.mul contMDiff_fst), f.2.1.comp contMDiff_fst⟩), ?_⟩
  apply HasCompactSupport.intro (IsCompact.prod hF (hF.mul hK.inv))
  intro p hp
  by_contra hn
  obtain ⟨hk, hf⟩ := mul_ne_zero_iff.mp hn
  apply hp
  refine ⟨subset_tsupport _ hf, p.1, subset_tsupport _ hf, (p.2⁻¹ * p.1)⁻¹,
    ?_, ?_⟩
  · simpa only [mem_inv, inv_inv] using subset_tsupport (k : G → ℂ) hk
  · simp only [mul_inv_rev, inv_inv, mul_inv_cancel_left]

theorem integral_leftDistributionConvolutionTest_mul (a : R.kFiniteDistributionAlgebra)
    (k f : D₀) :
    (∫ x, (R.leftDistributionConvolutionTest k a : G → ℂ) x * (f : G → ℂ) x ∂μ) =
      R.testApply (a : T) (fun y => ∫ g, (k : G → ℂ) g * (f : G → ℂ) (y * g) ∂μ) 1 := by
  let Φ : G × G → ℂ := fun p => (k : G → ℂ) (p.2⁻¹ * p.1) * (f : G → ℂ) p.1
  have hΦ : R.IsProductTest Φ := R.productTest_inv_mul k f
  have hA := IsIntegralExchange.of_mem_kFiniteDistributionAlgebra (μ := μ) a.property
  have hprod (x : G) : (R.leftDistributionConvolutionTest k a : G → ℂ) x * (f : G → ℂ) x =
      R.testApply (a : T) (fun y => Φ (x, y)) 1 := by
    let e := (Homeomorph.inv G).trans (Homeomorph.mulRight x)
    have he : ContMDiff I I ∞ e := (contMDiff_inv I ∞).mul contMDiff_const
    have hslice : (fun y => (k : G → ℂ) (y⁻¹ * x)) ∈ D₀ :=
      R.comp_mem_smoothTestFunctions k.2 e he
    have hΦx : (fun y => Φ (x, y)) =
        (f : G → ℂ) x • (fun y => (k : G → ℂ) (y⁻¹ * x)) := by
      funext y
      exact mul_comm _ _
    have hsmul : R.testApply (a : T) ((f : G → ℂ) x • (fun y => (k : G → ℂ) (y⁻¹ * x))) 1 =
        (f : G → ℂ) x * R.testApply (a : T) (fun y => (k : G → ℂ) (y⁻¹ * x)) 1 := by
      rw [R.testApply_of_mem _ (R.smoothTestFunctions.smul_mem _ hslice), R.testApply_of_mem _ hslice]
      change ((a : T) ((f : G → ℂ) x • ⟨_, hslice⟩) : G → ℂ) 1 = _
      rw [map_smul, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [hΦx, hsmul,
      R.leftDistributionConvolutionTest_eq, leftConvolution, R.distributionPairing_eq_testApply,
      mul_comm]
  have hshift (y : G) : (∫ x, Φ (x, y) ∂μ) =
      ∫ g, (k : G → ℂ) g * (f : G → ℂ) (y * g) ∂μ := by
    calc
      (∫ x, Φ (x, y) ∂μ) = ∫ g, Φ (y * g, y) ∂μ :=
        (integral_mul_left_eq_self (fun x => Φ (x, y)) y).symm
      _ = _ := by simp [Φ, inv_mul_cancel_left]
  simp_rw [hprod]
  rw [hA.integral_eq hΦ]
  simp_rw [hshift]

namespace CasimirForm

variable {R} (B : R.CasimirForm) [μ.Regular] [μ.IsMulRightInvariant] [μ.IsInvInvariant]

theorem tsupport_leftDistributionConvolutionTest_cartanWaveKernel_subset (b : ℝ)
    {a : ℝ → ℂ} (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
    {r : ℝ} (hr : 0 ≤ r) (hs : ∀ s, a s ≠ 0 → |s| ≤ r) (u : R.kFiniteDistributionAlgebra) :
    tsupport (R.leftDistributionConvolutionTest (B.cartanWaveKernel μ b a ha hc) u : G → ℂ) ⊆
      R.cartanTube B r := by
  intro g hg
  obtain ⟨k, hk, x, hx, rfl⟩ := R.tsupport_leftDistributionConvolutionTest_subset _ u hg
  obtain ⟨k', hk', Y, hY, hB, rfl⟩ := B.tsupport_cartanWaveKernel_subset μ b ha hc hr hs hx
  exact ⟨k * k', R.maximalCompact.mul_mem hk hk', Y, hY, hB, (mul_assoc _ _ _).symm⟩

theorem integral_leftDistributionConvolutionTest_cartanWaveKernel_mul (b : ℝ)
    {a : ℝ → ℂ} (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
    (u : R.kFiniteDistributionAlgebra) (f : D₀) :
    (∫ x, (R.leftDistributionConvolutionTest (B.cartanWaveKernel μ b a ha hc) u : G → ℂ) x *
      (f : G → ℂ) x ∂μ) =
      ((u : T) (B.cartanTestWaveAverageOnTests μ b a ha.continuous hc f) : G → ℂ) 1 := by
  rw [R.integral_leftDistributionConvolutionTest_mul μ]
  simp_rw [← B.cartanTestWaveAverageOnTests_apply_eq_integral_cartanWaveKernel μ b ha hc f]
  rw [R.testApply_of_mem _ (B.cartanTestWaveAverageOnTests μ b a ha.continuous hc f).property]

end CasimirForm

end Langlands.RealReductive.RealReductiveGroup
