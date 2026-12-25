import Langlands.Endoscopy.GlobalPacket.Exhaustion.HeckeKernels
import Langlands.Global.AdelicCompactKernelAverage
import Langlands.Global.AdelicSmoothConvolutionApproximation
import Langlands.Representation.Archimedean.CompactRepresentativeWeightDensity
import Langlands.Representation.Archimedean.CompactSmoothApproximation

/-! # Compact averages approximating smooth adelic kernels -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped Pointwise Topology
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Stabilization.Global Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Archimedean Langlands.CompactRepresentativeWeights Langlands.FiniteVectors

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion

section Weights

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
    (ν : Measure K) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]

omit [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K] in
private theorem finiteTranslateSpan {a : C(K, ℂ)} (ha : a ∈ finiteWeights) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : K => fun t => a (k⁻¹ * t))) := by
  let T := orbitSpan leftRegular a
  have : FiniteDimensional ℂ T := ha
  let L : C(K, ℂ) →ₗ[ℂ] (K → ℂ) := ContinuousMap.coeFnLinearMap ℂ
  apply Submodule.finiteDimensional_of_le (S₂ := T.map L)
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨k, rfl⟩
  exact ⟨leftRegular k a, Submodule.subset_span ⟨k, rfl⟩, rfl⟩

/-- Use a normalized continuous weight first, then approximate it in the uniform norm. -/
private theorem nearAtOne {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (F : C(K, E)) {ε : ℝ} (hε : 0 < ε) :
    ∃ a ∈ finiteWeights (K := K), ‖(∫ k, a k • F k ∂ν) - F 1‖ < ε := by
  have hU : {k : K | ‖F k - F 1‖ < ε / 2} ∈ 𝓝 (1 : K) :=
    (isOpen_lt (F.continuous.sub continuous_const).norm continuous_const).mem_nhds
      (by simpa using half_pos hε)
  obtain ⟨b, hb, hi, hn⟩ := CompactSmoothAverage.exists_normalized_weight ν 1 hU
  have hnear := CompactSmoothAverage.norm_integral_average_sub_le_of_support ν b F (F 1) hi hn
    (fun k hk => (hb k hk).le)
  have hp : 0 < ‖F‖ + 1 := by positivity
  obtain ⟨a, ha, hab⟩ := (dense_finiteWeights_of_compactGroup ν).exists_dist_lt b
    (div_pos (half_pos hε) hp)
  rw [dist_comm, dist_eq_norm, lt_div_iff₀ hp] at hab
  have hint (c : C(K, ℂ)) : Integrable (fun k => c k • F k) ν :=
    (c.continuous.smul F.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine ⟨a, ha, lt_of_le_of_lt (norm_sub_le_norm_sub_add_norm_sub _
    (∫ k, b k • F k ∂ν) _) ?_⟩
  rw [← integral_sub (hint a) (hint b)]
  have hdiff : ‖∫ k, a k • F k - b k • F k ∂ν‖ ≤ ‖a - b‖ * ‖F‖ := by
    simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const (μ := ν)
      (f := fun k => a k • F k - b k • F k) (C := ‖a - b‖ * ‖F‖)
      (Filter.Eventually.of_forall fun k => by
        rw [← sub_smul, norm_smul]
        exact mul_le_mul ((a - b).norm_coe_le_norm k) (F.norm_coe_le_norm k)
          (norm_nonneg _) (norm_nonneg _))
  nlinarith [norm_nonneg (a - b)]

/-- A common compact support turns uniform approximation into integral approximation. -/
private theorem nearAverage {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (f : K → X → ℂ) (hf : Continuous (fun p : K × X => f p.1 p.2))
    {S : Set X} (hs : IsCompact S) (h : ∀ k x, f k x ≠ 0 → x ∈ S) {ε : ℝ} (hε : 0 < ε) :
    ∃ a ∈ finiteWeights (K := K), (∫ x, ‖(∫ k, a k * f k x ∂ν) - f 1 x‖ ∂μ) < ε := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hs
  let F : C(K, C(S, ℂ)) := (⟨fun p : K × S => f p.1 p.2,
    hf.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))⟩ : C(K × S, ℂ)).curry
  let δ := ε / (μ.real S + 1)
  have hp : 0 < μ.real S + 1 := by positivity
  have hδ : 0 < δ := div_pos hε hp
  obtain ⟨a, ha, hnear⟩ := nearAtOne ν F hδ
  refine ⟨a, ha, ?_⟩
  let d := fun x => ‖(∫ k, a k * f k x ∂ν) - f 1 x‖
  have hpoint (x : S) : d x ≤ δ := by
    have hi : Integrable (fun k => a k • F k) ν :=
      (a.continuous.smul F.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have he : ((∫ k, a k • F k ∂ν) - F 1) x = (∫ k, a k * f k x.val ∂ν) - f 1 x.val := by
      change (ContinuousMap.evalCLM ℂ (M := ℂ) x) (∫ k, a k • F k ∂ν) - F 1 x = _
      rw [← (ContinuousMap.evalCLM ℂ (M := ℂ) x).integral_comp_comm hi]
      rfl
    unfold d
    rw [← he]
    exact (((∫ k, a k • F k ∂ν) - F 1).norm_coe_le_norm x).trans hnear.le
  have hoff (x : X) (hx : x ∉ S) : d x = 0 := by
    have hz (k : K) : f k x = 0 := Classical.byContradiction fun hk => hx (h k x hk)
    simp [d, hz]
  calc
    (∫ x, d x ∂μ) = ∫ x in S, d x ∂μ := (setIntegral_eq_integral_of_forall_compl_eq_zero hoff).symm
    _ ≤ ∫ _ in S, δ ∂μ := integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun _ => norm_nonneg _) (integrableOn_const hs.measure_ne_top)
      ((ae_restrict_mem hs.isClosed.measurableSet).mono fun x hx => hpoint ⟨x, hx⟩)
    _ = μ.real S * δ := by rw [setIntegral_const, smul_eq_mul]
    _ < (μ.real S + 1) * δ := mul_lt_mul_of_pos_right (lt_add_one _) hδ
    _ = ε := by rw [mul_comm, div_mul_cancel₀ _ hp.ne']

end Weights

/-- Evaluation at a variable point gives coefficients in a finite dual image. -/
private theorem coefficients {X K : Type*} (f : K → X → ℂ)
    (hf : FiniteDimensional ℂ (Submodule.span ℂ (range f))) :
    ∃ V : Submodule ℂ (K → ℂ), FiniteDimensional ℂ V ∧ ∀ x, (fun k => f k x) ∈ V := by
  let S := Submodule.span ℂ (range f)
  let v (k : K) : S := ⟨f k, Submodule.subset_span (mem_range_self k)⟩
  let T : Module.Dual ℂ S →ₗ[ℂ] (K → ℂ) :=
    { toFun := fun t k => t (v k)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact ⟨T.range, inferInstance, fun x => ⟨(LinearMap.proj x).comp S.subtype, rfl⟩⟩

open scoped CategoryTheory.MonObj

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]

local notation "A" => AdelicGroupPoints F G
local notation "A∞" => InfiniteAdelicGroupPoints F G
local notation "dg" => (Measure.haar : Measure A)

private theorem hecke_mem (D : HeckeData F G) (hx : D.X = ⊥) (ht : D.θ = .refl _)
    {f : A → ℂ} (hf : IsAdelicTestFunction F G f)
    (hr : IsInfiniteSubgroupFiniteFunction F G D.K f)
    (hl : IsInfiniteSubgroupFiniteFunction F G D.K (fun x => f x⁻¹)) : f ∈ D.space := by
  obtain ⟨V, hV, r⟩ := coefficients (fun k : D.K => fun x : A => f (x * ofInfinite F G k.val)) hr
  obtain ⟨W, hW, l⟩ := coefficients (fun k : D.K => fun x : A => f (x * ofInfinite F G k.val)⁻¹) hl
  obtain ⟨L, hL, hleft⟩ := hf.2.2
  obtain ⟨R, hR, hright⟩ := hf.1.2.2
  let U : OpenSubgroup (FiniteAdelicGroupPoints F G) := ⟨L, hL⟩ ⊓ ⟨R, hR⟩ ⊓ D.Kf
  refine ⟨hf.1, ⟨tsupport f, hf.2.1, fun x h => ⟨x, subset_tsupport f h, 1, mul_one _⟩⟩,
    ?_, ⟨V ⊔ W, inferInstance, U, inf_le_right⟩, ?_, ?_, ?_, ?_⟩
  · intro x z
    have hz : z = 1 := Subtype.ext (show z.val = 1 from Subgroup.mem_bot.mp (hx ▸ z.property))
    simp [hz]
  · intro x
    apply Submodule.mem_sup_right
    simpa only [mul_inv_rev, inv_inv] using l x⁻¹
  · intro x
    rw [ht]
    exact Submodule.mem_sup_left (r x)
  · exact fun k hk => hleft k hk.1.1
  · rw [ht]
    exact fun k hk => hright k hk.1.2

variable [LocallyOfFiniteType G.X.hom]

private theorem approximateSmooth {d : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (D : HeckeData F G) (hx : D.X = ⊥) (ht : D.θ = .refl _)
    (h : A → ℂ) (hh : IsAdelicTestFunction F G h) (ε : ℝ) (hε : 0 < ε) :
    ∃ f : D.space, (∫ x, ‖f.val x - h x‖ ∂dg) < ε := by
  let K := D.K
  let : CompactSpace K := isCompact_iff_compactSpace.mp D.compact
  let : MeasurableSpace K := borel K
  let : BorelSpace K := ⟨rfl⟩
  let ν : Measure K := Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts K)
  let : IsProbabilityMeasure ν :=
    ⟨Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts K))⟩
  let j : K →* A := (ofInfinite F G).toMonoidHom.comp K.subtype
  have hj : Continuous (j : K → A) := (ofInfinite F G).continuous.comp continuous_subtype_val
  have hjc := isCompact_range hj
  have hc : IsCompact (tsupport h) := hh.2.1
  obtain ⟨b, hb, hbr⟩ := nearAverage ν dg (fun k x => h (x * j k))
    (hh.1.1.comp (continuous_snd.mul (hj.comp continuous_fst))) (hc.mul hjc.inv)
    (fun k x hn => ⟨x * j k, subset_tsupport h hn, (j k)⁻¹,
      ⟨k, (inv_inv _).symm⟩, mul_inv_cancel_right x _⟩) (half_pos hε)
  let r := rightCompactKernelAverage ν b h
  have hr : IsAdelicTestFunction F G r := isAdelicTestFunction_rightCompactKernelAverage ν hsmooth b hh
  have hrfinite : IsInfiniteSubgroupFiniteFunction F G K r :=
    isInfiniteSubgroupFiniteFunction_rightCompactKernelAverage ν b ⟨h, hh.1.1⟩ (finiteTranslateSpan hb)
  have hrc : IsCompact (tsupport r) := hr.2.1
  obtain ⟨a, ha, hal⟩ := nearAverage ν dg (fun k x => r ((j k)⁻¹ * x))
    (hr.1.1.comp ((hj.comp continuous_fst).inv.mul continuous_snd)) (hjc.mul hrc)
    (fun k x hn => ⟨j k, mem_range_self k, (j k)⁻¹ * x, subset_tsupport r hn,
      mul_inv_cancel_left _ x⟩) (half_pos hε)
  let f := leftCompactKernelAverage ν a r
  have hf : IsAdelicTestFunction F G f := isAdelicTestFunction_leftCompactKernelAverage ν hsmooth a hr
  let rc : C(A, ℂ) := ⟨r, hr.1.1⟩
  have he : f ∈ D.space := hecke_mem D hx ht hf
    (isInfiniteSubgroupFiniteFunction_leftCompactKernelAverage ν a rc hrfinite)
    (isInfiniteSubgroupFiniteFunction_leftCompactKernelAverage_inv ν a rc (finiteTranslateSpan ha))
  simp only [map_one, mul_one, inv_one, one_mul] at hal hbr
  have hi {g : A → ℂ} (hg : IsAdelicTestFunction F G g) : Integrable g dg :=
    hg.1.1.integrable_of_hasCompactSupport hg.2.1
  refine ⟨⟨f, he⟩, ?_⟩
  calc
    (∫ x, ‖f x - h x‖ ∂dg) ≤ ∫ x, ‖f x - r x‖ + ‖r x - h x‖ ∂dg :=
      integral_mono ((hi hf).sub (hi hh)).norm
        (((hi hf).sub (hi hr)).norm.add ((hi hr).sub (hi hh)).norm)
        (fun x => norm_sub_le_norm_sub_add_norm_sub _ _ _)
    _ = (∫ x, ‖f x - r x‖ ∂dg) + ∫ x, ‖r x - h x‖ ∂dg :=
      integral_add ((hi hf).sub (hi hr)).norm ((hi hr).sub (hi hh)).norm
    _ < ε / 2 + ε / 2 := add_lt_add hal hbr
    _ = ε := add_halves _

theorem heckeKernels : HeckeKernelsStatement := by
  intro levels F _ _ G _ _ d hs D hx ht
  refine ⟨approximateSmooth hs D hx ht, ?_⟩
  intro L hL S U hopen hunit δ hδ
  obtain ⟨h, hh, hu, hp, hi⟩ := exists_normalizedAdelicTestFunction hs (hopen.mem_nhds hunit)
  obtain ⟨f, hf⟩ := approximateSmooth hs D hx ht _ hh δ hδ
  obtain ⟨b, hb⟩ := f.property.2.2.2
  obtain ⟨V, hV, hv⟩ := (levels D L hL).2.1 b S
  have hl := (hv V (le_refl _)).2 f.val f.property hb
  have hs' : f.val ∈ D.symmetric (fun _ => .refl _) := by
    rw [(levels D L hL).2.2.2.2]
    exact f.property
  have hint : Integrable h (Measure.haar : Measure (AdelicGroupPoints F G)) := by
    by_contra hn
    exact one_ne_zero (hi.symm.trans (integral_undef hn))
  exact ⟨⟨V, f.val, hl, hs'⟩, hV, h, hint,
    hp, hi, (subset_tsupport h).trans hu, hf⟩

end Langlands.Endoscopy.GlobalPacket.Exhaustion
