import Langlands.Representation.RealReductive.CasimirCoefficientCutoff
import Langlands.Representation.RealReductive.KFiniteDistributionConvolution

/-! # Right convolution on tests as a bilinear transpose -/

noncomputable section

open Filter Function Langlands.LinearLieGroup MeasureTheory Set
open scoped ContDiff Manifold Pointwise

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G}

private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞

local notation "I" => 𝓘(ℝ, R.lieAlgebra)
local notation "D₀" => R.smoothTestFunctions
local notation "T" => Module.End ℂ D₀
local notation "τ" x => LinearEquiv.toLinearMap (R.leftTranslateSmoothTest x)

private theorem rightSlice_mem (p : D₀) (x : G) :
    (fun y => (p : G → ℂ) (x * y⁻¹)) ∈ D₀ :=
  R.comp_mem_smoothTestFunctions p.2 ((Homeomorph.inv G).trans (Homeomorph.mulLeft x))
    (contMDiff_const.mul (contMDiff_inv I ∞))

private theorem productTest_mul_inv (p f : D₀) :
    R.IsProductTest (fun z : G × G => (p : G → ℂ) (z.1 * z.2⁻¹) * (f : G → ℂ) z.1) := by
  let := R.t2Space
  let K := tsupport (p : G → ℂ)
  let F := tsupport (f : G → ℂ)
  have hK : IsCompact K := p.2.2
  have hF : IsCompact F := f.2.2
  have hm : ContDiff ℝ ∞ (fun z : ℂ × ℂ => z.1 * z.2) := contDiff_fst.mul contDiff_snd
  refine ⟨hm.contMDiff.comp ((contMDiff_prod_module_iff
    (fun z : G × G => ((p : G → ℂ) (z.1 * z.2⁻¹), (f : G → ℂ) z.1))).mpr
      ⟨p.2.1.comp (contMDiff_fst.mul contMDiff_snd.inv), f.2.1.comp contMDiff_fst⟩), ?_⟩
  apply HasCompactSupport.intro (IsCompact.prod hF (hK.inv.mul hF))
  intro z hz
  by_contra hn
  obtain ⟨hp, hf⟩ := mul_ne_zero_iff.mp hn
  apply hz
  refine ⟨subset_tsupport _ hf, (z.1 * z.2⁻¹)⁻¹, ?_, z.1, subset_tsupport _ hf, ?_⟩
  · simpa only [Set.mem_inv, inv_inv] using subset_tsupport (p : G → ℂ) hp
  · simp

private theorem productTest_mul (p f : D₀) :
    R.IsProductTest (fun z : G × G => (p : G → ℂ) z.1 * (f : G → ℂ) (z.1 * z.2)) := by
  let := R.t2Space
  have hm : ContDiff ℝ ∞ (fun z : ℂ × ℂ => z.1 * z.2) := contDiff_fst.mul contDiff_snd
  refine ⟨hm.contMDiff.comp ((contMDiff_prod_module_iff
    (fun z : G × G => ((p : G → ℂ) z.1, (f : G → ℂ) (z.1 * z.2)))).mpr
      ⟨p.2.1.comp contMDiff_fst, f.2.1.comp (contMDiff_fst.mul contMDiff_snd)⟩), ?_⟩
  apply HasCompactSupport.intro (p.2.2.isCompact.prod (p.2.2.isCompact.inv.mul f.2.2.isCompact))
  intro z hz
  by_contra hn
  obtain ⟨hp, hf⟩ := mul_ne_zero_iff.mp hn
  apply hz
  exact ⟨subset_tsupport _ hp, z.1⁻¹, by simpa only [Set.mem_inv, inv_inv] using subset_tsupport _ hp,
    z.1 * z.2, subset_tsupport _ hf, inv_mul_cancel_left _ _⟩

variable [MeasurableSpace G] {μ : Measure G}

namespace IsIntegralExchange

theorem tsupport_rightConvolution_subset {a : T} (ha : R.IsIntegralExchange μ a) (p : D₀) :
    tsupport (R.rightConvolution p a) ⊆ tsupport (p : G → ℂ) * (R.maximalCompact : Set G) := by
  let := R.t2Space
  apply closure_minimal _ (p.2.2.isCompact.mul R.isCompact_maximalCompact).isClosed
  intro x hx
  change R.distributionPairing a (fun y => (p : G → ℂ) (x * y⁻¹)) ≠ 0 at hx
  rw [R.distributionPairing_eq_testApply, R.testApply_of_mem a (rightSlice_mem p x)] at hx
  obtain ⟨y, hy, k, hk, h⟩ := ha.tsupport_subset ⟨_, rightSlice_mem p x⟩ (subset_tsupport _ hx)
  have hy' : y = k⁻¹ := eq_inv_of_mul_eq_one_left h
  have ht : (x * y⁻¹) ∈ tsupport (p : G → ℂ) := by
    change y ∈ tsupport ((p : G → ℂ) ∘ ((Homeomorph.inv G).trans (Homeomorph.mulLeft x))) at hy
    rw [tsupport_comp_eq_preimage] at hy
    exact hy
  exact ⟨x * y⁻¹, ht, y, hy' ▸ R.maximalCompact.inv_mem hk, inv_mul_cancel_right x y⟩

omit [MeasurableSpace G] in
private theorem rightConvolution_mul_eq (a : T) (p f : D₀) (x : G) :
    R.rightConvolution p a x * (f : G → ℂ) x =
      R.testApply a (fun y => (p : G → ℂ) (x * y⁻¹) * (f : G → ℂ) x) 1 := by
  have h := rightSlice_mem p x
  have he : (fun y => (p : G → ℂ) (x * y⁻¹) * (f : G → ℂ) x) =
      (f : G → ℂ) x • (fun y => (p : G → ℂ) (x * y⁻¹)) := funext fun _ => mul_comm _ _
  rw [rightConvolution, R.distributionPairing_eq_testApply, R.testApply_of_mem _ h, he,
    R.testApply_of_mem _ (R.smoothTestFunctions.smul_mem _ h)]
  change _ = (a ((f : G → ℂ) x • (⟨_, h⟩ : D₀)) : G → ℂ) 1
  rw [map_smul, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

theorem rightConvolution_mem {a : T} (ha : R.IsIntegralExchange μ a) (p : D₀) :
    R.rightConvolution p a ∈ D₀ := by
  let := R.t2Space
  obtain ⟨f, U, -, hU, hf⟩ := exists_smoothTest_eqOn_nhds_isCompact (R := R)
    (p.2.2.isCompact.mul R.isCompact_maximalCompact) (contMDiff_const (c := (1 : ℂ)))
  have he (x : G) : R.rightConvolution p a x =
      R.testApply a (fun y => (p : G → ℂ) (x * y⁻¹) * (f : G → ℂ) x) 1 := by
    rw [← rightConvolution_mul_eq]
    by_cases h : R.rightConvolution p a x = 0
    · rw [h, zero_mul]
    · rw [show (f : G → ℂ) x = 1 from hf (hU (ha.tsupport_rightConvolution_subset p
        (subset_tsupport _ h))), mul_one]
  rw [funext he]
  have h := ha.isProductTest (productTest_mul_inv p f)
  exact ⟨h.1.comp (contMDiff_id.prodMk contMDiff_const), h.hasCompactSupport_fst 1⟩

/-- Right convolution with a distribution, as an endomorphism of smooth tests. -/
def rightTestAction {a : T} (ha : R.IsIntegralExchange μ a) : T where
  toFun p := ⟨_, ha.rightConvolution_mem p⟩
  map_add' p q := by
    apply Subtype.ext
    funext x
    change R.rightConvolution (p + q : D₀) a x = R.rightConvolution p a x + R.rightConvolution q a x
    simp only [rightConvolution, R.distributionPairing_eq_testApply,
      R.testApply_of_mem _ (rightSlice_mem _ _)]
    exact congrArg (fun t : D₀ => (t : G → ℂ) 1)
      (map_add a ⟨_, rightSlice_mem p x⟩ ⟨_, rightSlice_mem q x⟩)
  map_smul' c p := by
    apply Subtype.ext
    funext x
    change R.rightConvolution (c • p : D₀) a x = c * R.rightConvolution p a x
    simp only [rightConvolution, R.distributionPairing_eq_testApply,
      R.testApply_of_mem _ (rightSlice_mem _ _)]
    exact congrArg (fun t : D₀ => (t : G → ℂ) 1) (map_smul a c ⟨_, rightSlice_mem p x⟩)

theorem integral_rightTestAction_mul [BorelSpace G] [μ.IsMulRightInvariant]
    {a : T} (ha : R.IsIntegralExchange μ a) (haL : ∀ x : G, Commute a (τ x)) (p f : D₀) :
    (∫ x, (ha.rightTestAction p : G → ℂ) x * (f : G → ℂ) x ∂μ) =
      ∫ x, (p : G → ℂ) x * (a f : G → ℂ) x ∂μ := by
  have hr (x : G) : (p : G → ℂ) x * (a f : G → ℂ) x =
      R.testApply a (fun y => (p : G → ℂ) x * (f : G → ℂ) (x * y)) 1 := by
    have he : (fun y => (p : G → ℂ) x * (f : G → ℂ) (x * y)) =
        (p : G → ℂ) x • (R.leftTranslateSmoothTest x⁻¹ f : G → ℂ) := by
      funext y
      rw [Pi.smul_apply, R.leftTranslateSmoothTest_apply, inv_inv, smul_eq_mul]
    have hc := DFunLike.congr_fun (haL x⁻¹).eq f
    change a (R.leftTranslateSmoothTest x⁻¹ f) = R.leftTranslateSmoothTest x⁻¹ (a f) at hc
    rw [he, R.testApply_of_mem _ (R.smoothTestFunctions.smul_mem _
      (R.leftTranslateSmoothTest x⁻¹ f).2)]
    change _ = (a ((p : G → ℂ) x • R.leftTranslateSmoothTest x⁻¹ f) : G → ℂ) 1
    rw [map_smul, hc, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul,
      R.leftTranslateSmoothTest_apply, inv_inv, mul_one]
  change (∫ x, R.rightConvolution p a x * (f : G → ℂ) x ∂μ) = _
  simp_rw [rightConvolution_mul_eq, hr]
  rw [ha.integral_eq (productTest_mul_inv p f), ha.integral_eq (productTest_mul p f)]
  congr 2
  funext y
  simpa only [mul_inv_cancel_right] using
    (integral_mul_right_eq_self (μ := μ)
      (fun x => (p : G → ℂ) (x * y⁻¹) * (f : G → ℂ) x) y).symm

end IsIntegralExchange
end Langlands.RealReductive.RealReductiveGroup
