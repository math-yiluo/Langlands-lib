import Langlands.Endoscopy.GlobalPacket.Exhaustion.SliceL1
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # From the uniform estimate on the support rectangle to L¹ -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open MeasureTheory

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion

private theorem norm_bound {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : C(X, ℂ),
      (∫ x, ‖f x‖ ∂μ) ≤ ‖ContinuousMap.toLp 2 μ ℂ f‖ * C := by
  refine ⟨(μ Set.univ ^ (1 / 2 : ℝ)).toReal, ENNReal.toReal_nonneg, fun f => ?_⟩
  have hf := f.continuous.aestronglyMeasurable (μ := μ)
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) (by norm_num) hf
  norm_num at h
  rw [integral_norm_eq_lintegral_enorm hf, ← eLpNorm_one_eq_lintegral_enorm hf,
    Lp.norm_def, eLpNorm_congr_ae (ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) μ f),
    ← ENNReal.toReal_mul]
  apply ENNReal.toReal_mono _ h
  refine ENNReal.mul_ne_top ?_ (ENNReal.rpow_lt_top_of_nonneg (by norm_num)
    (measure_ne_top μ _)).ne
  rw [← eLpNorm_congr_ae (ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) μ f)]
  exact (Lp.memLp _).eLpNorm_lt_top.ne

private def products {X Y : Type} (f : X × Y → ℂ) : Submodule ℂ (X × Y → ℂ) :=
  Submodule.span ℂ {g | ∃ (x : X) (y : Y), ∀ p, g p = f (x, p.2) * f (p.1, y)}

private theorem properties {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X × Y → ℂ} (hf : Continuous f) {A : Set X} {B : Set Y}
    (h : ∀ p ∉ A ×ˢ B, f p = 0) {g : X × Y → ℂ} (hg : g ∈ products f) :
    Continuous g ∧ ∀ p ∉ A ×ˢ B, g p = 0 := by
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨x, y, he⟩ := hg
    refine ⟨by rw [funext he]; fun_prop, ?_⟩
    intro p hp
    rw [he]
    by_cases hx : p.1 ∈ A
    · rw [h (x, p.2) (fun h' => hp ⟨hx, h'.2⟩), zero_mul]
    · rw [h (p.1, y) (fun h' => hx h'.1), mul_zero]
  | zero => exact ⟨continuous_const, fun _ _ => rfl⟩
  | add g k _ _ hg hk =>
    exact ⟨hg.1.add hk.1, fun p hp => by simp [hg.2 p hp, hk.2 p hp]⟩
  | smul c g _ hg => exact ⟨continuous_const.smul hg.1, fun p hp => by simp [hg.2 p hp]⟩

private theorem lift_family {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [BorelSpace X] (A : Set X) (B : Set Y)
    [CompactSpace A] [CompactSpace B] (m : Measure A) [IsFiniteMeasure m]
    (f : X × Y → ℂ) (u : C(B, C(A, ℂ))) (hu : ∀ y x, u y x = f (x.val, y.val))
    (F : C(B, Lp ℂ 2 m)) (hF : ∀ y, F y = ContinuousMap.toLp 2 m ℂ (u y))
    (G : C(B, Lp ℂ 2 m)) (hG : G ∈ Submodule.span ℂ {g : C(B, Lp ℂ 2 m) |
      ∃ (x : A) (a : B), ∀ y, g y = u y x • F a}) :
    ∃ g ∈ products f, ∀ y : B, ∃ v : C(A,ℂ),
      (∀ x : A, v x = g (x.val, y.val)) ∧ G y = ContinuousMap.toLp 2 m ℂ v := by
  induction hG using Submodule.span_induction with
  | mem G hG =>
    obtain ⟨x, a, h⟩ := hG
    refine ⟨fun p => f (x.val,p.2) * f (p.1,a.val), Submodule.subset_span
      ⟨x.val, a.val, fun _ => rfl⟩, fun y => ⟨u y x • u a, ?_, ?_⟩⟩
    · intro t
      simp [hu]
    · rw [h, hF, map_smul]
  | zero => exact ⟨0, Submodule.zero_mem _, fun _ => ⟨0, fun _ => rfl, by simp⟩⟩
  | add G H _ _ hG hH =>
    obtain ⟨g, hg, he⟩ := hG
    obtain ⟨k, hk, he'⟩ := hH
    refine ⟨g + k, (products f).add_mem hg hk, fun y => ?_⟩
    obtain ⟨v, hv, h⟩ := he y
    obtain ⟨w, hw, h'⟩ := he' y
    exact ⟨v + w, fun x => by simp [hv,hw], by simp [h,h']⟩
  | smul c G _ hG =>
    obtain ⟨g, hg, he⟩ := hG
    refine ⟨c • g, (products f).smul_mem c hg, fun y => ?_⟩
    obtain ⟨v, hv, h⟩ := he y
    exact ⟨c • v, fun x => by simp [hv], by simp [h]⟩

theorem sliceL1 : SliceL1Statement := by
  intro approx X Y _ _ _ _ _ _ _ _ _ _ μ ν _ _ _ _ f hf hc ε hε
  let A := Prod.fst '' tsupport f
  let B := Prod.snd '' tsupport f
  have hA : IsCompact A := hc.image continuous_fst
  have hB : IsCompact B := hc.image continuous_snd
  have h : ∀ p ∉ A ×ˢ B, f p = 0 := by
    intro p hp
    by_contra hn
    have ht := subset_tsupport f (show p ∈ Function.support f from hn)
    exact hp ⟨⟨p, ht, rfl⟩, ⟨p, ht, rfl⟩⟩
  have : CompactSpace A := isCompact_iff_compactSpace.mp hA
  have : CompactSpace B := isCompact_iff_compactSpace.mp hB
  let m := Measure.comap (Subtype.val : A → X) μ
  have : IsFiniteMeasure m := by
    constructor
    change Measure.comap (Subtype.val : A → X) μ Set.univ < ⊤
    rw [comap_subtype_coe_apply hA.measurableSet, Set.image_univ, Subtype.range_coe]
    exact hA.measure_lt_top
  let u : C(B, C(A, ℂ)) := ⟨fun y => ⟨fun x => f (x.val, y.val), by fun_prop⟩, by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : B × A => f (p.2.val, p.1.val))
    fun_prop⟩
  let F : C(B, Lp ℂ 2 m) := ⟨fun y => ContinuousMap.toLp 2 m ℂ (u y), by fun_prop⟩
  obtain ⟨C, hC, hbound⟩ := norm_bound m
  let δ := ε / (ν.real B * C + 1)
  have hpos : 0 < ν.real B * C + 1 := by positivity
  have hδ : 0 < δ := div_pos hε hpos
  have hap := approx m u F (fun _ => rfl)
  obtain ⟨G, hG, hdist⟩ := Metric.mem_closure_iff.mp hap δ hδ
  obtain ⟨g, hg, hg'⟩ := lift_family A B m f u (fun _ _ => rfl) F (fun _ => rfl) G hG
  obtain ⟨hgc, hgz⟩ := properties hf h hg
  have hgs := HasCompactSupport.intro (hA.prod hB) hgz
  refine ⟨g, hg, hgc, hgs, ?_⟩
  have hi : Integrable (fun p => ‖f p - g p‖) (μ.prod ν) :=
    ((hf.sub hgc).integrable_of_hasCompactSupport (hc.sub hgs)).norm
  have he (y : Y) (hy : y ∈ B) : (∫ x, ‖f (x,y) - g (x,y)‖ ∂μ) ≤ δ * C := by
    let a : B := ⟨y,hy⟩
    obtain ⟨v, hv, hv'⟩ := hg' a
    have hzero (x : X) (hx : x ∉ A) : ‖f (x,y) - g (x,y)‖ = 0 := by
      have hn : (x,y) ∉ A ×ˢ B := fun hh => hx hh.1
      simp [h _ hn, hgz _ hn]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
      ← integral_subtype_comap hA.measurableSet]
    have heq : (fun x : A => ‖f (x.val,y) - g (x.val,y)‖) = fun x => ‖(u a - v) x‖ := by
      funext x
      rw [ContinuousMap.sub_apply, hv]
      rfl
    rw [heq]
    refine (hbound (u a - v)).trans (mul_le_mul_of_nonneg_right ?_ hC)
    rw [map_sub, ← hv']
    rw [dist_eq_norm, ContinuousMap.norm_lt_iff _ hδ] at hdist
    exact (hdist a).le
  have hz (y : Y) (hy : y ∉ B) : (∫ x, ‖f (x,y) - g (x,y)‖ ∂μ) = 0 := by
    have hn (x : X) : (x,y) ∉ A ×ˢ B := fun hh => hy hh.2
    simp [fun x => h _ (hn x), fun x => hgz _ (hn x)]
  rw [integral_prod_symm _ hi, ← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  refine lt_of_le_of_lt (setIntegral_mono_on hi.integral_prod_right.integrableOn
    (integrableOn_const hB.measure_lt_top.ne) hB.measurableSet he) ?_
  rw [setIntegral_const, smul_eq_mul]
  calc
    ν.real B * (δ * C) < δ * (ν.real B * C + 1) := by linarith
    _ = ε := div_mul_cancel₀ _ hpos.ne'

end Langlands.Endoscopy.GlobalPacket.Exhaustion
