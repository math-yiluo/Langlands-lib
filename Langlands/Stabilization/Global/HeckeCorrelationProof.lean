import Langlands.Stabilization.Global.HeckeCorrelation
import Langlands.Global.AdelicGroupPolish
import Langlands.Automorphic.GroupSchemeManifoldSmooth
import Langlands.Geometry.Manifold.SmoothGroupParametricIntegral
import Langlands.Representation.Archimedean.RealInductionStagesFamily
import Mathlib.MeasureTheory.Group.Integral

/-! # Closure under translated correlations -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory Set Filter
open scoped CategoryTheory.MonObj Classical ContDiff Manifold Topology ComplexConjugate
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.InfiniteAdelicGroupPoints Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Geometry.Manifold

namespace Langlands.Stabilization.Global
namespace HeckeCorrelation

section Smooth
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [Group H] [TopologicalSpace H] [ChartedSpace E H] [LieGroup 𝓘(ℝ,E) ∞ H]
  [IsTopologicalGroup H] [LocallyCompactSpace H]
  {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]

local notation "I" => 𝓘(ℝ,E)

/-- Smooth at infinity, locally constant in the parameter before translation. -/
private def Family (E H Y : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [ChartedSpace E H] [TopologicalSpace Y] :=
  {u : Y → H → ℂ // (∀ a, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ (u a)) ∧
    ∀ a, ∀ᶠ b in 𝓝 a, u b = u a}

private theorem smooth_integral (ν : Measure Y) [IsLocallyFiniteMeasure ν]
    {w : Y → ℂ} (hw : Continuous w) (hk : HasCompactSupport w)
    {p : Y → H} (hp : Continuous p) (u : Family E H Y) :
    ContMDiff I 𝓘(ℝ,ℂ) ∞ (fun x => ∫ a, w a * u.val a (p a * x) ∂ν) := by
  let step (X : GroupLieAlgebra I H) (U : Family E H Y) : Family E H Y :=
    ⟨fun a => groupDirectionalValue I X (U.val a),
      fun a => contMDiff_groupDirectionalValue I X (U.property.1 a), fun a => by
        filter_upwards [U.property.2 a] with b hb
        rw [hb]⟩
  let t (U : Family E H Y) (a : Y) (x : H) := U.val a (p a * x)
  have ht (U : Family E H Y) (a) : ContMDiff I 𝓘(ℝ,ℂ) ∞ (t U a) :=
    (U.property.1 a).comp (contMDiff_const.mul contMDiff_id)
  have hc (U : Family E H Y) : Continuous (fun z : Y × H => t U z.1 z.2) := by
    refine continuous_iff_continuousAt.mpr fun z => ?_
    have hh : Continuous fun y : Y × H => U.val z.1 (p y.1 * y.2) :=
      (U.property.1 z.1).continuous.comp ((hp.comp continuous_fst).mul continuous_snd)
    apply hh.continuousAt.congr_of_eventuallyEq
    filter_upwards [continuous_fst.continuousAt.eventually (U.property.2 z.1)] with b hb
    simp only [t, hb]
  let f (U : Family E H Y) (a : Y) := w a • t U a
  refine (contMDiff_integral_of_dominated_invariantDerivatives («μ» := ν) (f := f)
    step ?_ ?_ ?_ ?_).1 u
  · intro U a
    exact ((ContinuousLinearMap.mul ℝ ℂ (w a)).contDiff.contMDiff).comp (ht U a)
  · intro U a X
    ext1 x
    rw [show f U a = w a • t U a from rfl, groupDirectionalValue_const_smul I X _ (ht U a)]
    dsimp only [t]
    rw [groupDirectionalValue_leftTranslation]
    rfl
  · intro U x
    exact (hw.mul ((hc U).comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable
  · intro U x
    obtain ⟨V,hV,hx⟩ := exists_compact_mem_nhds x
    obtain ⟨B,hB⟩ := (hk.prod hV).exists_bound_of_continuousOn (hc U).continuousOn
    refine ⟨V,hx,fun a => ‖w a‖ * B, (hw.integrable_of_hasCompactSupport hk).norm.mul_const B, ?_⟩
    intro a y hy
    change ‖w a * t U a y‖ ≤ _
    rw [norm_mul]
    by_cases ha : w a = 0
    · simp [ha]
    exact mul_le_mul_of_nonneg_left (hB (a,y) ⟨subset_tsupport w ha,hy⟩) (norm_nonneg _)

end Smooth

variable {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
local notation "A" => AdelicGroupPoints F G
local notation "Ai" => InfiniteAdelicGroupPoints F G
local notation "Af" => FiniteAdelicGroupPoints F G

set_option maxHeartbeats 600000 in
private theorem smooth (red : IsConnectedReductive G) (M : HaarData A)
    {f : A → ℂ} (hf : IsAdelicSmoothFunction F G f) (hk : HasCompactSupport f)
    (g : A) (b : Af) :
    functionInfiniteSlice F G (M.correlation f g) b ∈ InfinitePlotSmoothFunctions F G := by
  let : Smooth G.X.hom := red.smooth
  let := M.measurable
  let := M.borel
  let := M.haar
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := reductiveChartedSpace F G red
  let := reductiveLieGroup F G red
  let p (a : A) := (infinite F G (a * g))⁻¹
  let q (a : A) := b⁻¹ * finite F G (a * g)
  have hp : Continuous p := ((infinite F G).continuous.comp (continuous_id.mul continuous_const)).inv
  have hq : Continuous q := continuous_const.mul
    ((finite F G).continuous.comp (continuous_id.mul continuous_const))
  let u (a : A) (x : Ai) := conj (f (pair F G x⁻¹ (q a)))
  have hu (a) : ContMDiff 𝓘(ℝ, smoothModel F red.smoothDimension) 𝓘(ℝ,ℂ) ∞ (u a) := by
    have h := (reductive_isPlotSmooth_iff_contMDiff F G red _).mp (hf.2.1 (q a))
    exact Complex.conjCLE.contDiff.contMDiff.comp (h.comp contMDiff_id.inv)
  have hl (a : A) : ∀ᶠ a' in 𝓝 a, u a' = u a := by
    obtain ⟨L,hL,hfL⟩ := hf.2.2
    have hh : Continuous fun z => (q a)⁻¹ * q z := continuous_const.mul hq
    filter_upwards [hh.continuousAt.eventually (hL.mem_nhds
      (show (q a)⁻¹ * q a ∈ L by simp))] with a' ha'
    funext x
    have he := hfL _ ha' (pair F G x⁻¹ (q a))
    rw [ofFinite_eq_pair, pair_mul, mul_one, mul_inv_cancel_left] at he
    exact congrArg (conj : ℂ → ℂ) he
  apply (reductive_isPlotSmooth_iff_contMDiff F G red _).mpr
  have he (x : Ai) (a : A) : (pair F G x b)⁻¹ * a * g = pair F G (p a * x)⁻¹ (q a) := by
    rw [← pair_projections F G ((pair F G x b)⁻¹ * a * g)]
    simp only [map_mul, map_inv, infinite_pair, finite_pair, p, q, mul_inv_rev, inv_inv, mul_assoc]
  have eq : functionInfiniteSlice F G (M.correlation f g) b =
      fun x => ∫ a, f a * u a (p a * x) ∂M.vol := by
    funext x
    simp only [functionInfiniteSlice, HaarData.correlation, he, u]
  rw [eq]
  exact smooth_integral M.vol hf.1 hk hp (⟨u,hu,hl⟩ : Family (smoothModel F red.smoothDimension) Ai A)

private theorem conj_bound {K : Type} (U : Submodule ℂ (K → ℂ)) [FiniteDimensional ℂ U] :
    ∃ V : Submodule ℂ (K → ℂ), V.FG ∧ ∀ f ∈ U, (fun k => conj (f k)) ∈ V := by
  let L : U →ₗ[ℝ] (K → ℂ) :=
    { toFun := fun f k => conj (f.val k)
      map_add' := by intro f g; ext1 k; simp
      map_smul' := by intro c f; ext1 k; simp [Complex.real_smul] }
  obtain ⟨s,hs⟩ := (show L.range.FG from Submodule.FG.of_finite)
  refine ⟨_,Submodule.fg_span (R := ℂ) s.finite_toSet,fun f hf => ?_⟩
  apply Submodule.span_le_restrictScalars ℝ ℂ (s : Set (K → ℂ))
  rw [hs]
  exact LinearMap.mem_range_self L ⟨f,hf⟩

section Group
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (M : HaarData H) {f : H → ℂ}

private theorem left (f : H → ℂ) (g k x : H) :
    M.correlation f g (k⁻¹ * x) = by
      let := M.measurable
      exact ∫ a, f (k⁻¹ * a) * conj (f (x⁻¹ * a * g)) ∂M.vol := by
  let := M.measurable
  let := M.borel
  let := M.haar
  unfold HaarData.correlation
  rw [← integral_mul_left_eq_self (fun a => f a * conj (f ((k⁻¹ * x)⁻¹ * a * g))) k⁻¹]
  simp only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]

omit [IsTopologicalGroup H] in
private theorem right (f : H → ℂ) (g k x : H) :
    M.correlation f g (x * k) = by
      let := M.measurable
      exact ∫ a, f a * conj (f (k⁻¹ * (x⁻¹ * a * g))) ∂M.vol := by
  simp only [HaarData.correlation, mul_inv_rev, mul_assoc]

private theorem continuous_corr [SecondCountableTopology H] [LocallyCompactSpace H] [T2Space H]
    (hf : Continuous f) (hk : HasCompactSupport f) (g : H) :
    Continuous (M.correlation f g) := by
  let := M.measurable
  let := M.borel
  let := M.haar
  let w (x a : H) := f a * conj (f (x⁻¹ * a * g))
  have hw : Continuous w.uncurry := by
    change Continuous (fun z : H × H => f z.2 * conj (f (z.1⁻¹ * z.2 * g)))
    fun_prop
  have he : M.correlation f g = fun x => ∫ a in tsupport f, w x a ∂M.vol := by
    funext x
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro a ha
    have hz : f a = 0 := Classical.byContradiction fun h => ha (subset_tsupport f h)
    simp [w,hz]
  rw [he]
  exact continuous_parametric_integral_of_continuous hw hk

private theorem compact_corr (hk : HasCompactSupport f) (g : H) :
    HasCompactSupport (M.correlation f g) := by
  let := M.measurable
  apply HasCompactSupport.of_support_subset_isCompact
    ((hk.prod hk).image (show Continuous fun z : H × H => z.1 * g * z.2⁻¹ by fun_prop))
  intro x hx
  obtain ⟨a,ha⟩ := exists_ne_zero_of_integral_ne_zero
    (show (∫ a, f a * conj (f (x⁻¹ * a * g)) ∂M.vol) ≠ 0 from hx)
  refine ⟨(a,x⁻¹ * a * g), ⟨subset_tsupport f (left_ne_zero_of_mul ha),
    subset_tsupport f (fun h => ha (by simp [h]))⟩, ?_⟩
  dsimp
  group

private theorem integrable_left (hf : Continuous f) (hk : HasCompactSupport f) (g x k : H) :
    let := M.measurable
    Integrable (fun a => f (k⁻¹ * a) * conj (f (x⁻¹ * a * g))) M.vol := by
  let := M.measurable
  let := M.borel
  let := M.haar
  have hh : HasCompactSupport (fun a => f (k⁻¹ * a)) :=
    hk.comp_homeomorph (Homeomorph.mulLeft k⁻¹)
  exact (show Continuous (fun a => f (k⁻¹ * a) * conj (f (x⁻¹ * a * g))) by
    fun_prop).integrable_of_hasCompactSupport hh.mul_right

private theorem integrable_right (hf : Continuous f) (hk : HasCompactSupport f) (g x k : H) :
    let := M.measurable
    Integrable (fun a => f a * conj (f (k⁻¹ * (x⁻¹ * a * g)))) M.vol := by
  let := M.measurable
  let := M.borel
  let := M.haar
  exact (show Continuous (fun a => f a * conj (f (k⁻¹ * (x⁻¹ * a * g)))) by
    fun_prop).integrable_of_hasCompactSupport hk.mul_right

end Group

open Langlands.Archimedean.InductionStages

set_option maxHeartbeats 650000 in
private theorem bounds {D : HeckeData F G}
    (M : HaarData A) (ht : ∀ x, D.θ x = x) {f : A → ℂ} (hf : Continuous f)
    (hk : HasCompactSupport f) {b : D.Bound} (hb : D.HasBound b f) (g : A) :
    ∃ c : D.Bound, D.HasBound c (M.correlation f g) := by
  let := M.measurable
  let := M.borel
  let := M.haar
  have := b.finite
  obtain ⟨V,hV,hc⟩ := conj_bound b.coeff
  let c : D.Bound := ⟨b.coeff ⊔ V, Module.Finite.iff_fg.mpr (Submodule.FG.of_finite.sup hV),
    b.level,b.le⟩
  refine ⟨c,?_,?_,?_,?_⟩
  · intro x
    simp_rw [left]
    apply (show b.coeff ≤ c.coeff from le_sup_left)
    apply integral_mem M.vol b.coeff
      (w := fun a (k : D.K) => f ((ofInfinite F G k.val)⁻¹ * a) * conj (f (x⁻¹ * a * g)))
    · intro a
      simp_rw [mul_comm _ (conj _)]
      exact b.coeff.smul_mem _ (hb.1 a)
    · exact fun k => integrable_left M hf hk g x (ofInfinite F G k.val)
  · intro x
    simp_rw [ht, right]
    apply (show V ≤ c.coeff from le_sup_right)
    have : FiniteDimensional ℂ V := Module.Finite.iff_fg.mpr hV
    apply integral_mem M.vol V
      (w := fun a (k : D.K) => f a * conj (f ((ofInfinite F G k.val)⁻¹ * (x⁻¹ * a * g))))
    · exact fun a => V.smul_mem _ (hc _ (hb.1 (x⁻¹ * a * g)))
    · exact fun k => integrable_right M hf hk g x (ofInfinite F G k.val)
  · intro k h x
    simpa only [map_inv, inv_inv, hb.2.2.1 k h, HaarData.correlation] using
      left M f g (ofFinite F G k⁻¹) x
  · intro k h x
    rw [ht, right]
    simp_rw [← map_inv, hb.2.2.1 _ (b.level.inv_mem h)]
    rfl

end HeckeCorrelation

open HeckeCorrelation

theorem heckeCorrelation : HeckeCorrelationStatement := by
  intro F _ _ G _ D M red hz ht f hf g
  let : Smooth G.X.hom := red.smooth
  have hk : HasCompactSupport f := by
    obtain ⟨C,hC,h⟩ := hf.2.1
    apply HasCompactSupport.of_support_subset_isCompact hC
    intro x hx
    obtain ⟨y,hy,z,rfl⟩ := h x hx
    have h1 : z.val = 1 := Subgroup.mem_bot.mp (hz.le z.property)
    rwa [h1, mul_one]
  obtain ⟨b,hb⟩ := hf.2.2.2
  obtain ⟨c,hc⟩ := bounds M ht hf.1.1 hk hb g
  refine ⟨⟨continuous_corr M hf.1.1 hk g, smooth red M hf.1 hk g,
    c.level.toSubgroup,c.level.isOpen',?_⟩,?_,?_,c,hc⟩
  · intro k h x
    simpa only [ht] using hc.2.2.2 k h x
  · refine ⟨_,compact_corr M hk g,fun x hx => ⟨x,subset_tsupport _ hx,1,mul_one _⟩⟩
  · intro x z
    have he : z = 1 := Subtype.ext (Subgroup.mem_bot.mp (hz.le z.property))
    simp [he]

end Langlands.Stabilization.Global
