import Langlands.Endoscopy.Real.ProductRealRotationTraceLocalTests
import Langlands.Analysis.TraceClassKernelDiagonalCore
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.InnerProductSpace.Dual

/-! # Weighted square norm bounds for trace densities -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame

open RealReductive RealReductive.RealReductiveGroup MeasureTheory Filter Set
open scoped RealReductive _root_.InnerProductSpace ComplexConjugate
open Analysis.OperatorIdeals
open private KernelDiagonal.ae_summable_norm from Langlands.Analysis.TraceClassKernelDiagonalCore

private theorem represent_bound {V H : Type*} [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : V →ₗ[ℂ] ℂ) (P : V →ₗ[ℂ] H) (C : ℝ) (h : ∀ f, ‖T f‖ ≤ C * ‖P f‖) :
    ∃ r : H, ∀ f, T f = ⟪r,P f⟫_ℂ := by
  have hk : LinearMap.ker P.rangeRestrict ≤ LinearMap.ker T := by
    rw [LinearMap.ker_rangeRestrict]
    intro f hf
    have hh := h f
    rw [LinearMap.mem_ker.mp hf,norm_zero,mul_zero] at hh
    exact LinearMap.mem_ker.mpr (norm_le_zero_iff.mp hh)
  let L := LinearMap.liftOfSurjective P.surjective_rangeRestrict ⟨T,hk⟩
  have he (f) : L (P.rangeRestrict f) = T f := LinearMap.equivOfSurjective_apply _ hk
  have hb (y : LinearMap.range P) : ‖L y‖ ≤ C * ‖y‖ := by
    obtain ⟨f,rfl⟩ := P.surjective_rangeRestrict y
    rw [he]
    exact h f
  obtain ⟨M,hM,_⟩ := exists_extension_norm_eq _ (L.mkContinuous C hb)
  refine ⟨(InnerProductSpace.toDual ℂ H).symm M,fun f => ?_⟩
  rw [InnerProductSpace.toDual_symm_apply]
  exact (he f).symm.trans (hM (P.rangeRestrict f)).symm

section Factor
variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [T2Space Y]
  {ν : Measure Y} {b : Y → ℂ}

private theorem integrable_majorant (hb : LocallyIntegrable b ν) (K : CompactExhaustion Y) :
    ∃ d : Y → ℝ, Integrable d ν ∧ (∀ y, 0 ≤ d y) ∧ ∀ n, ∃ c : ℝ, 0 < c ∧
      ∀ᵐ y ∂ν, y ∈ K n → c * ‖b y‖ ≤ d y := by
  let B (n : ℕ) := (K n).indicator (fun y => ‖b y‖)
  have hB (n) : Integrable (B n) ν :=
    (integrable_indicator_iff (K.isCompact n).measurableSet).mpr
      (hb.integrableOn_isCompact (K.isCompact n)).norm
  have hpos (n y) : 0 ≤ B n y := indicator_nonneg (fun _ _ => norm_nonneg _) _
  let A (n) := ∫ y, ‖B n y‖ ∂ν
  have hA (n) : 0 ≤ A n := integral_nonneg fun _ => norm_nonneg _
  let c (n : ℕ) := (1 / 2 : ℝ) ^ n / (1 + A n)
  have hc (n) : 0 < c n := by unfold c; positivity
  let F (n y) := c n * B n y
  have hi (n) : Integrable (F n) ν := (hB n).const_mul _
  have hF (n y) : 0 ≤ F n y := mul_nonneg (hc n).le (hpos n y)
  have hs : Summable (fun n => ∫ y, ‖F n y‖ ∂ν) := by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_)
      (summable_geometric_of_lt_one (r := (1/2 : ℝ)) (by norm_num) (by norm_num))
    simp_rw [F,norm_mul,Real.norm_of_nonneg (hc n).le,integral_const_mul]
    change c n * A n ≤ _
    calc
      _ ≤ c n * (1 + A n) := mul_le_mul_of_nonneg_left (by linarith) (hc n).le
      _ = _ := div_mul_cancel₀ _ (by positivity : 1 + A n ≠ 0)
  refine ⟨fun y => ∑' n, F n y,KernelDiagonal.integrable_tsum_of_summable_integral_norm hi hs,
    fun y => tsum_nonneg (fun n => hF n y), fun n => ⟨c n,hc n,?_⟩⟩
  filter_upwards [KernelDiagonal.ae_summable_norm hi hs] with y hy hyn
  have h := hy.of_norm.le_tsum n (fun i _ => hF i y)
  simpa only [F,B,indicator_of_mem hyn] using h

private theorem ratio_bound {a b : ℂ} {d c : ℝ} (hc : 0 < c) (hd : c * ‖b‖ ≤ d) :
    ‖a * (b / (Real.sqrt d : ℂ))‖ ^ 2 ≤ ‖(a * a) * b‖ / c := by
  by_cases hb : b = 0
  · simp [hb]
  have hb' := norm_pos_iff.mpr hb
  have hd' := (mul_pos hc hb').trans_le hd
  rw [norm_mul,norm_div,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow,div_pow,Real.sq_sqrt hd'.le,← mul_div_assoc,norm_mul,norm_mul,
    div_le_div_iff₀ hd' hc]
  apply le_trans _ (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ ‖a‖ * ‖a‖ * ‖b‖))
  exact le_of_eq (by ring)

variable [SecondCountableTopology Y]

private theorem factor_density (hb : LocallyIntegrable b ν) (K : CompactExhaustion Y) :
    ∃ (w : Y → ℂ) (r : Lp ℂ 2 ν), (∀ t : Y → ℂ, Continuous t → HasCompactSupport t →
      MemLp (fun y => t y * w y) 2 ν) ∧ b =ᵐ[ν] fun y => w y * conj (r y) := by
  obtain ⟨d,hd,hd₀,hK⟩ := integrable_majorant hb K
  let u (y) : ℂ := (Real.sqrt (d y) : ℂ)
  have hm : AEStronglyMeasurable u ν :=
    (Complex.continuous_ofReal.comp Real.continuous_sqrt).comp_aestronglyMeasurable hd.aestronglyMeasurable
  have hu : MemLp u 2 ν := by
    rw [memLp_two_iff_integrable_sq_norm hm]
    simpa only [u,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (hd₀ _)] using hd
  refine ⟨fun y => b y / u y,hu.toLp u,fun t ht htc => ?_,?_⟩
  · obtain ⟨n,hn⟩ := K.exists_superset_of_isCompact htc
    obtain ⟨c,hc,h⟩ := hK n
    have hi := (hb.integrable_smul_left_of_hasCompactSupport (ht.mul ht) htc.mul_right).norm.div_const c
    have hw := (hb.aestronglyMeasurable.aemeasurable.div hm.aemeasurable).aestronglyMeasurable
    apply (memLp_two_iff_integrable_sq_norm (ht.aestronglyMeasurable.mul hw)).mpr
    refine hi.mono' ((ht.aestronglyMeasurable.mul hw).norm.pow 2) ?_
    filter_upwards [h] with y hy
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases ht₀ : t y = 0
    · simp [ht₀]
    exact ratio_bound hc (hy (hn (subset_tsupport t ht₀)))
  · choose c hc h using hK
    filter_upwards [hu.coeFn_toLp,ae_all_iff.mpr h] with y hy hy'
    rw [hy,show conj (u y) = u y from Complex.conj_ofReal _]
    by_cases hby : b y = 0
    · simp [hby]
    obtain ⟨n,hn⟩ := K.exists_mem y
    have hp := (mul_pos (hc n) (norm_pos_iff.mpr hby)).trans_le (hy' n hn)
    exact (div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne')).symm
end Factor

universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {μ : Measure R.zeroGroup}

/-- Multiply the restriction of a test to the norm-one subgroup by a fixed weight. -/
def weightedSlice (μ : Measure R.zeroGroup) (w : R.zeroGroup → ℂ)
    (hw : ∀ f : TestFunction R 1, MemLp (fun y : R.zeroGroup => f.val y * w y) 2 μ) :
    TestFunction R 1 →ₗ[ℂ] Lp ℂ 2 μ where
  toFun f := (hw f).toLp _
  map_add' f g := by
    refine ((hw (f + g)).toLp_eq_toLp_iff ((hw f).add (hw g))).mpr ?_
    exact ae_of_all _ fun y => add_mul (f.val y) (g.val y) (w y)
  map_smul' a f := by
    refine ((hw (a • f)).toLp_eq_toLp_iff ((hw f).const_smul a)).mpr ?_
    exact ae_of_all _ fun y => mul_assoc a (f.val y) (w y)

private theorem weightedSlice_integral (w : R.zeroGroup → ℂ)
    (hw : ∀ f : TestFunction R 1, MemLp (fun y : R.zeroGroup => f.val y * w y) 2 μ)
    (r : Lp ℂ 2 μ) (f : TestFunction R 1) :
    TraceIntegral μ (fun y : R.zeroGroup => f.val y * (w y * conj (r y)))
      ⟪r, weightedSlice μ w hw f⟫_ℂ := by
  let P := weightedSlice μ w hw f
  have hp : P =ᵐ[μ] fun y : R.zeroGroup => f.val y * w y := (hw f).coeFn_toLp
  have he : (fun y => ⟪r y, P y⟫_ℂ) =ᵐ[μ]
      fun y : R.zeroGroup => f.val y * (w y * conj (r y)) := by
    filter_upwards [hp] with y hy
    rw [RCLike.inner_apply,hy,mul_assoc]
  exact ⟨(L2.integrable_inner r P).congr he,(L2.inner_def r P).trans (integral_congr_ae he)⟩

open scoped ContDiff Manifold
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

/-- A linear functional has an absolutely convergent density on smooth tests exactly
when one weighted square norm controls it. The weight may depend on the functional. -/
theorem hasSliceDensity_iff_weightedSlice (hR : R.IsInnerType) (T : TestFunction R 1 →ₗ[ℂ] ℂ) :
    HasSliceDensity μ T ↔ ∃ (w : R.zeroGroup → ℂ)
      (hw : ∀ f : TestFunction R 1, MemLp (fun y : R.zeroGroup => f.val y * w y) 2 μ)
      (C : ℝ), ∀ f, ‖T f‖ ≤ C * ‖weightedSlice μ w hw f‖ := by
  constructor
  · rintro ⟨b,hb⟩
    have : T2Space G := R.t2Space
    have := R.locallyCompactSpace_zeroGroup
    have := R.secondCountableTopology_zeroGroup
    let := R.expChartedSpace
    have hl : LocallyIntegrable b μ := (locallyIntegrable_iff_tests hR b).mpr fun f => (hb f).1
    obtain ⟨w,r,ht,he⟩ := factor_density hl (CompactExhaustion.choice R.zeroGroup)
    have hw (f : TestFunction R 1) : MemLp (fun y : R.zeroGroup => f.val y * w y) 2 μ := by
      obtain ⟨hf,hc,_⟩ := (mem_testFunction R).mp f.property
      exact ht _ (hf.continuous.comp continuous_subtype_val) hc
    refine ⟨w,hw,‖r‖,fun f => ?_⟩
    have h : T f = ⟪r, weightedSlice μ w hw f⟫_ℂ := by
      rw [(hb f).2,(weightedSlice_integral w hw r f).2]
      exact integral_congr_ae (EventuallyEq.mul (EventuallyEq.refl _ _) he)
    rw [h]
    exact norm_inner_le_norm _ _
  · rintro ⟨w,hw,C,h⟩
    obtain ⟨r,hr⟩ := represent_bound T (weightedSlice μ w hw) C h
    refine ⟨fun y => w y * conj (r y),fun f => ?_⟩
    rw [hr f]
    exact weightedSlice_integral w hw r f

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame
