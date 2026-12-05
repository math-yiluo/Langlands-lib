import Langlands.Analysis.CompactSubgroupAverageDuality
import Langlands.Automorphic.GroupSchemeSingleParabolicL2Smoothing
import Langlands.Global.AdelicBiFiniteConvolutionApproximation
import Langlands.Global.InfiniteAdelicModularCharacter
import Langlands.Representation.CompactRepresentativeWeights

/-! # Detecting parabolic periods after bi-finite smoothing -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MeasureTheory NumberField Set
open scoped CategoryTheory.MonObj CompactlySupported Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Automorphic.GroupSchemeFunctions

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.CompactRepresentativeWeights

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local notation "A" => AdelicGroupPoints F G
local notation "dg" => (Measure.haar : Measure A)

section Compact

variable {K : Subgroup (InfiniteAdelicGroupPoints F G)} [CompactSpace K]
  {dk : Measure K} [dk.IsHaarMeasure]

private theorem eq_zero_of_integral_finiteWeights
    (hDense : Dense (finiteWeights (K := K) : Set C(K, ℂ))) (ψ : C(K, ℂ))
    (h : ∀ b : C(K, ℂ), b ∈ finiteWeights → (∫ k, b k * ψ k ∂dk) = 0) : ψ = 0 := by
  let L (w : C(K, ℂ)) := ∫ k, (starRingEnd ℂ) (w k) * ψ k ∂dk
  have hL : Continuous L := Langlands.Analysis.CompactAverage.continuous_integral_conj_mul dk ψ
  have hc : IsClosed {w : C(K, ℂ) | L w = 0} := isClosed_eq hL continuous_const
  have hs : (finiteWeights (K := K) : Set C(K, ℂ)) ⊆ {w | L w = 0} := by
    intro w hw
    exact h (star w) (finite_star hw)
  have he : L ψ = 0 := (closure_minimal hs hc) (hDense ψ)
  ext k
  exact Langlands.Analysis.CompactAverage.eq_zero_of_integral_conj_mul_self dk ψ he k

private theorem finiteDimensional_weightTranslates {H : Type*} [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] {w : C(H, ℂ)} (hw : w ∈ finiteWeights) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : H => fun t => w (k⁻¹ * t))) := by
  let L : C(H, ℂ) →ₗ[ℂ] (H → ℂ) := ContinuousMap.coeFnLinearMap ℂ
  change FiniteDimensional ℂ (Submodule.span ℂ (Set.range (L ∘ fun k : H => leftRegular k w)))
  rw [Set.range_comp, ← Submodule.map_span]
  have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : H => leftRegular k w)) :=
    (mem_finiteWeights w).mp hw
  infer_instance

private theorem rightConvolution_one_eq_zero_of_biFinite
    (dk : Measure K) [dk.IsHaarMeasure] {d : ℕ}
    (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hDense : Dense (finiteWeights (K := K) : Set C(K, ℂ)))
    (f : C(A, ℂ))
    (hzero : ∀ h : A → ℂ, IsAdelicTestFunction F G h →
      IsInfiniteSubgroupFiniteFunction F G K h →
      IsInfiniteSubgroupFiniteFunction F G K (fun x => h x⁻¹) →
      rightConvolution F G h f 1 = 0) : f 1 = 0 := by
  let j (k : K) : A := ofInfinite F G k.val
  have hj : Continuous j := (ofInfinite F G).continuous.comp continuous_subtype_val
  have testZero (h : A → ℂ) (hh : IsAdelicTestFunction F G h) :
      rightConvolution F G h f 1 = 0 := by
    have rightZero (b : C(K, ℂ)) (hb : b ∈ finiteWeights) :
        rightConvolution F G (rightCompactKernelAverage dk b h) f 1 = 0 := by
      let r := rightCompactKernelAverage dk b h
      have hr := isAdelicTestFunction_rightCompactKernelAverage dk hsmooth b hh
      let rc : C(A, ℂ) := ⟨r, hr.1.1⟩
      have hrK := isInfiniteSubgroupFiniteFunction_rightCompactKernelAverage
        dk b ⟨h, hh.1.1⟩ (finiteDimensional_weightTranslates hb)
      let ψ : C(K, ℂ) := ⟨fun k => rightConvolution F G r f (j k),
        ((rightConvolutionEnd hsmooth hr) f).continuous.comp hj⟩
      have hψ := eq_zero_of_integral_finiteWeights hDense ψ (dk := dk) (fun a ha => by
        have hz := hzero _ (isAdelicTestFunction_leftCompactKernelAverage dk hsmooth a hr)
          (isInfiniteSubgroupFiniteFunction_leftCompactKernelAverage dk a rc hrK)
          (isInfiniteSubgroupFiniteFunction_leftCompactKernelAverage_inv dk a rc
            (finiteDimensional_weightTranslates ha))
        rw [rightConvolution_leftCompactKernelAverage dk a hr.1.1 hr.2.1 f.continuous] at hz
        simp only [one_mul] at hz
        exact hz)
      have he : ψ 1 = 0 := by rw [hψ, ContinuousMap.zero_apply]
      simpa only [ψ, ContinuousMap.coe_mk, j, Subgroup.coe_one, map_one] using he
    let Ψ (k : K) (g : A) := h g * f (g * (j k)⁻¹)
    have hΨ : Continuous (Function.uncurry Ψ) := (hh.1.1.comp continuous_snd).mul
      (f.continuous.comp (continuous_snd.mul (hj.comp continuous_fst).inv))
    have hsupport (k : K) {g : A} (hg : g ∉ tsupport h) : Ψ k g = 0 := by
      simp only [Ψ, image_eq_zero_of_notMem_tsupport hg, zero_mul]
    let ψ : C(K, ℂ) := ⟨fun k => ∫ g, Ψ k g ∂dg, by
      rw [← continuousOn_univ]
      exact continuousOn_integral_of_compact_support («μ» := dg) hh.2.1.isCompact
        hΨ.continuousOn (fun k g _ hg => hsupport k hg)⟩
    have hψ := eq_zero_of_integral_finiteWeights hDense ψ (dk := dk) (fun b hb => by
      let ζ (k : K) (g : A) := b k * Ψ k g
      have hζ : Continuous (Function.uncurry ζ) := (b.continuous.comp continuous_fst).mul hΨ
      have hζs : HasCompactSupport (Function.uncurry ζ) := by
        refine HasCompactSupport.of_support_subset_isCompact (isCompact_univ.prod hh.2.1.isCompact) ?_
        rintro ⟨k, g⟩ hg
        refine ⟨mem_univ _, ?_⟩
        by_contra hn
        exact hg (by simp only [Function.uncurry, ζ, hsupport k hn, mul_zero])
      calc
        (∫ k, b k * ψ k ∂dk) = ∫ k, ∫ g, ζ k g ∂dg ∂dk := by
          simp only [ψ, ContinuousMap.coe_mk, ζ, integral_const_mul]
        _ = ∫ g, ∫ k, ζ k g ∂dk ∂dg := integral_integral_swap_of_hasCompactSupport hζ hζs
        _ = rightConvolution F G (rightCompactKernelAverage dk b h) f 1 := by
          rw [rightConvolution_rightCompactKernelAverage dk b hh.1.1 hh.2.1 f.continuous]
          simp only [rightConvolution, one_mul, ζ, Ψ, ← integral_const_mul]
          congr 1 with g
          congr 1 with k
          change b k * (h g * f (g * (j k)⁻¹)) = h g * (b k * f (g * (j k)⁻¹))
          ac_rfl
        _ = 0 := rightZero b hb)
    have he : ψ 1 = 0 := by rw [hψ, ContinuousMap.zero_apply]
    simpa only [ψ, ContinuousMap.coe_mk, Ψ, j, Subgroup.coe_one, map_one, inv_one,
      mul_one, rightConvolution, one_mul] using he
  by_contra hn
  let ε := ‖f 1‖ / 2
  have hε : 0 < ε := div_pos (norm_pos_iff.mpr hn) (by norm_num)
  obtain ⟨h, hh, hclose⟩ := exists_rightConvolution_approximation hsmooth
    (fun _ : Fin 1 => f) (C := {1}) (isCompact_singleton) hε
  have hbound := hclose 0 1 (mem_singleton 1)
  rw [testZero _ hh, zero_sub, norm_neg] at hbound
  exact (not_le_of_gt (half_lt_self (norm_pos_iff.mpr hn))) hbound

end Compact

variable (F G) (hPD : ParabolicDynamicStatement.{u}) (hG : IsConnectedReductive G)
  (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G)
  (hi : Function.Injective (characterRestrict i)) [(characterRestrict i).range.FiniteIndex]
  (I : Type u) [Fintype I] (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of F)) I)
  (hc : IsCentral i)
  [(Measure.haar : Measure (normOneSubgroup F G)).IsMulRightInvariant]
  (P : ProperRationalParabolic G)

local notation "Q" => PositiveRationalQuotient F G T i
local notation "μQ" => positiveRationalQuotientHaarMeasure F G T i
local notation "μG₁" => (Measure.haar : Measure (normOneSubgroup F G))
local notation "period" => properParabolicPositivePeriod F G hPD hG T i P

/-- A fixed parabolic period is zero if it vanishes after every smooth bi-finite
convolution kernel for a compact subgroup with dense representative weights. -/
def GroupSchemeParabolicBiFiniteRecoveryStatement : Prop :=
  ∀ {d : ℕ}, SmoothOfRelativeDimension d G.X.hom →
    ∀ (K : Subgroup (InfiniteAdelicGroupPoints F G)) [CompactSpace K],
      Dense (finiteWeights (K := K) : Set C(K, ℂ)) →
      ∀ v : Lp ℂ 2 μQ,
        (∀ (h : A → ℂ) (hh : IsAdelicTestFunction F G h),
          IsInfiniteSubgroupFiniteFunction F G K h →
          IsInfiniteSubgroupFiniteFunction F G K (fun x => h x⁻¹) →
          period (haarQuotientL2IntegratedAction F G T i hi I e hc dg h
            (hh.1.1.integrable_of_hasCompactSupport hh.2.1) v) =ᵐ[μG₁] 0) →
        period v =ᵐ[μG₁] 0

theorem groupSchemeParabolicBiFiniteRecovery :
    GroupSchemeParabolicBiFiniteRecoveryStatement F G hPD hG T i hi I e hc P := by
  intro d hsmooth K inst hDense v hzero
  apply (properParabolicPositivePeriod_ae_eq_zero_iff_tests F G hPD hG T i hi I e hc P v).2
  intro test
  obtain ⟨ℓ, hℓ⟩ := (groupSchemeParabolicL2Closedness F G hPD hG T i hi I e hc).2.1 P test
  rw [← (hℓ v).2]
  let orbit := haarQuotientL2OrbitMap F G T i hi I e hc v
  let f : C(A, ℂ) := ⟨fun a => ℓ (orbit a), ℓ.continuous.comp orbit.continuous⟩
  have hf1 : f 1 = ℓ v := by
    simp only [f, orbit, ContinuousMap.coe_mk, haarQuotientL2OrbitMap_apply, map_one]
    rfl
  rw [← hf1]
  apply rightConvolution_one_eq_zero_of_biFinite Measure.haar hsmooth hDense f
  intro h hh hR hL
  have hint : Integrable h dg := hh.1.1.integrable_of_hasCompactSupport hh.2.1
  let w := haarQuotientL2IntegratedAction F G T i hi I e hc dg h hint v
  have hw := (properParabolicPositivePeriod_ae_eq_zero_iff_tests F G hPD hG T i hi I e hc
    P w).1 (hzero h hh hR hL) test
  rw [← (hℓ w).2] at hw
  dsimp only [w] at hw
  rw [haarQuotientL2IntegratedAction_apply,
    ← ℓ.integral_comp_comm (haarQuotientL2ActionIntegrand_integrable F G T i hi I e hc dg h hint v)] at hw
  simpa only [rightConvolution, one_mul, f, ContinuousMap.coe_mk, orbit,
    haarQuotientL2OrbitMap_apply, map_smul, smul_eq_mul] using hw

end Langlands.Automorphic.GroupSchemeFunctions
