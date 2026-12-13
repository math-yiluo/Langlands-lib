import Langlands.Representation.RealReductive.EllipticOrbitalWeightReductionStatement
import Langlands.Representation.RealReductive.CompactCentralizerLengthProof
import Langlands.Representation.RealReductive.SphericalXiWeightMajorants
import Langlands.Representation.RealReductive.ZeroGroupLieAlgebra

noncomputable section
set_option autoImplicit false
open Langlands.LinearLieGroup MeasureTheory MeasureTheory.Measure Set Filter Topology
open scoped ENNReal NNReal Langlands.RealReductive

namespace Langlands.RealReductive.RealReductiveGroup
universe u v
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

local notation "V" => (Set.ofPred (fun y : R.zeroGroup => R.IsEllipticRegular (y : G)))

private def ellipticWeight (d : R.IwasawaCoordinates) (r : ℝ) (g : R.zeroGroup) : ℝ :=
  sphericalXi d (g : G) * (1 + R.cartanLength (g : G)) ^ (-r)

private theorem weight_cont (d : R.IwasawaCoordinates) (r : ℝ) :
    Continuous (R.ellipticWeight d r) := by
  unfold ellipticWeight
  simpa only [ sphericalXiWeight, Complex.ofReal_re, Function.comp_def] using
    Complex.continuous_re.comp (continuous_sphericalXiWeight d r)

private theorem weight_nonneg (d : R.IwasawaCoordinates) (r : ℝ) (g : R.zeroGroup) :
    0 ≤ R.ellipticWeight d r g :=
  mul_nonneg (sphericalXi_pos d (g : G)).le (Real.rpow_nonneg
    (add_nonneg zero_le_one (R.cartanLength_nonneg _)) _)

open private schwartzDerivativeSeminorm_lt_top_of_compact schwartzDerivativeSeminorm_le_of_weighted_norm
  from Langlands.Representation.RealReductive.SphericalXiWeightMajorants

private theorem compact_majorants (hI : R.IsInnerType) (d : R.IwasawaCoordinates)
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] {n : ℕ}
    (left right : Fin n → List R.zeroGroupLieAlgebra) (s : Fin n → ℝ) :
    ∃ (r : ℝ) (_ : 0 ≤ r) (f : ℕ → R.zeroGroup → ℝ) (B : Fin n → ℝ≥0),
      Monotone f ∧ (∀ j g, 0 ≤ f j g) ∧ (∀ g, ∃ j, R.ellipticWeight d r g ≤ f j g) ∧
      (∀ j, Continuous (f j) ∧ HasCompactSupport (f j)) ∧
      (∀ j, R.schwartzSpace d (fun g => (f j g : ℂ))) ∧
      ∀ j i, schwartzDerivativeSeminorm d (left i) (right i) (s i) (fun g => (f j g : ℂ)) ≤ B i := by
  let r := ∑ i : Fin n, max 0 (s i)
  have hr : 0 ≤ r := Finset.sum_nonneg fun i _ => le_max_left _ _
  have hs (i : Fin n) : s i ≤ r := (le_max_right 0 (s i)).trans
    (Finset.single_le_sum (f := fun i => max 0 (s i)) (fun j _ => le_max_left _ _) (Finset.mem_univ i))
  let W := R.ellipticWeight d r
  have hW := R.weight_cont d r
  have hW₀ := R.weight_nonneg d r
  have hBase (g : R.zeroGroup) : 1 ≤ 1 + R.cartanLength (g : G) :=
    le_add_of_nonneg_right (R.cartanLength_nonneg _)
  have hTranslate : HasCompactTranslateBounds W := by
    change HasCompactTranslateBounds
      ((fun g : G => sphericalXi d g * (1 + R.cartanLength g) ^ (-r)) ∘ R.zeroGroup.subtype)
    intro S T hS hT
    exact HasCompactTranslateBounds.comp
      (W := fun g : G => sphericalXi d g * (1 + R.cartanLength g) ^ (-r))
      (R.hasCompactTranslateBounds_sphericalWeight hI d hr) R.zeroGroup.subtype continuous_subtype_val
      (S := S) (T := T) hS hT
  obtain ⟨f, hfMono, hfNonneg, hfDom, hfSmooth, hfCompact, hfBound⟩ :=
    R.exists_smoothing_majorants hI μ hW hW₀ hTranslate
  choose B hB₀ hB using fun i : Fin n => hfBound (left i) (right i)
  refine ⟨r, hr, f, fun i => ⟨B i, hB₀ i⟩, hfMono, hfNonneg, hfDom, ?_, ?_, ?_⟩
  · intro j
    have h : Continuous (fun g => (f j g : ℂ)) ∧ HasCompactSupport (fun g => (f j g : ℂ)) :=
      hfCompact j [] []
    exact ⟨by simpa [Function.comp_def] using Complex.continuous_re.comp h.1,
      by simpa [Function.comp_def] using h.2.comp_left (g := Complex.re) Complex.zero_re⟩
  · intro j
    exact ⟨hfSmooth j, fun l r s _ => schwartzDerivativeSeminorm_lt_top_of_compact R d l r s _
        (hfCompact j l r).1 (hfCompact j l r).2⟩
  · intro j i
    let b : ℝ≥0 := ⟨B i, hB₀ i⟩
    have hcoe : ENNReal.ofReal (B i) = (b : ℝ≥0∞) := @ENNReal.ofReal_coe_nnreal b
    change schwartzDerivativeSeminorm d (left i) (right i) (s i) (fun g => (f j g : ℂ)) ≤
      (b : ℝ≥0∞)
    rw [← hcoe]
    apply schwartzDerivativeSeminorm_le_of_weighted_norm R
    intro g
    let x := 1 + R.cartanLength (g : G)
    let ξ := sphericalXi d (g : G)
    have hx : 0 < x := zero_lt_one.trans_le (hBase g)
    have hξ : 0 < ξ := sphericalXi_pos d (g : G)
    have hWeight : W g * (ξ⁻¹ * x ^ (s i)) ≤ 1 := by
      calc
        W g * (ξ⁻¹ * x ^ (s i)) = x ^ (-r + s i) := by
          change (ξ * x ^ (-r)) * (ξ⁻¹ * x ^ (s i)) = _
          rw [Real.rpow_add hx]
          calc
            _ = (ξ * ξ⁻¹) * (x ^ (-r) * x ^ (s i)) := by ring
            _ = _ := by rw [mul_inv_cancel₀ hξ.ne', one_mul]
        _ ≤ x ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le (hBase g) (by linarith [hs i])
        _ = 1 := Real.rpow_zero _
    calc
      _ ≤ (B i * W g) * (ξ⁻¹ * x ^ (s i)) :=
        mul_le_mul_of_nonneg_right (hB i j g) (mul_nonneg (inv_nonneg.mpr hξ.le) (Real.rpow_nonneg hx.le _))
      _ = B i * (W g * (ξ⁻¹ * x ^ (s i))) := mul_assoc _ _ _
      _ ≤ B i := mul_le_of_le_one_right (hB₀ i) hWeight

private theorem weight_estimate (hT : EllipticOrbitalTemperedStatement R) (hI : R.IsInnerType)
    (d : R.IwasawaCoordinates) (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] :
    ∃ r : ℝ, 0 ≤ r ∧
      (∀ y ∈ V, Integrable (fun x => R.ellipticWeight d r (x⁻¹ * y * x)) μ) ∧
      ∀ C ⊆ V, IsCompact C → ∃ M : ℝ, ∀ y ∈ C,
        (∫ x, R.ellipticWeight d r (x⁻¹ * y * x) ∂μ) ≤ M := by
  obtain ⟨n,l,q,s,h⟩ := hT hI d μ inferInstance
  obtain ⟨r, hr, f, b, hm, hp, hd, hc, hf, hb⟩ := R.compact_majorants hI d μ l q s
  let W (y x : R.zeroGroup) := R.ellipticWeight d r (x⁻¹ * y * x)
  have hw (y) : Continuous (W y) := (R.weight_cont d r).comp (show
    Continuous (fun x : R.zeroGroup => x⁻¹ * y * x) by fun_prop)
  have hnn (y x) : 0 ≤ W y x := R.weight_nonneg d r _
  have hbound (C : Set R.zeroGroup) (hC : C ⊆ V) (hK : IsCompact C) :
      ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ y ∈ C, (∫⁻ x, ENNReal.ofReal (W y x) ∂μ) ≤ M := by
    obtain ⟨B,hB⟩ := h C hC hK
    refine ⟨B * ∑ i, (b i : ℝ≥0∞), ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.sum_ne_top.mpr (fun _ _ => ENNReal.coe_ne_top)), fun y hy => ?_⟩
    let F (j : ℕ) (x : R.zeroGroup) := ENNReal.ofReal (f j (x⁻¹ * y * x))
    have hF (j) : Measurable (F j) := ((hc j).1.comp (show
      Continuous (fun x : R.zeroGroup => x⁻¹ * y * x) by fun_prop)).measurable.ennreal_ofReal
    have hFm : Monotone F := fun _ _ hij x => ENNReal.ofReal_le_ofReal (hm hij _)
    calc
      _ ≤ ∫⁻ x, ⨆ j, F j x ∂μ := by
        apply lintegral_mono
        intro x
        obtain ⟨j,hj⟩ := hd (x⁻¹ * y * x)
        exact (ENNReal.ofReal_le_ofReal hj).trans (le_iSup (fun i => F i x) j)
      _ ≤ _ := by
        rw [lintegral_iSup hF hFm]
        exact iSup_le fun j => (hB y hy (f j) (hp j) (hc j).2 (hf j)).trans
          (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => hb j i)) bot_le)
  refine ⟨r,hr,?_,?_⟩
  · intro y hy
    obtain ⟨M,hM,hMy⟩ := hbound {y} (singleton_subset_iff.mpr hy) isCompact_singleton
    refine ⟨(hw y).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def]
    have he (x) : ‖W y x‖ₑ = ENNReal.ofReal (W y x) := by
      rw [← ofReal_norm, Real.norm_of_nonneg (hnn y x)]
    change (∫⁻ x, ‖W y x‖ₑ ∂μ) < ⊤
    simp_rw [he]
    exact (hMy y (mem_singleton _)).trans_lt (lt_top_iff_ne_top.mpr hM)
  · intro C hC hK
    obtain ⟨M,hM,hMy⟩ := hbound C hC hK
    refine ⟨M.toReal, fun y hy => ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (hnn y)) (hw y).aestronglyMeasurable]
    exact ENNReal.toReal_mono hM (hMy y hy)

private theorem length_compact_bound (r : ℝ) :
    ∃ K : Set G, IsCompact K ∧ ∀ g, R.cartanLength g ≤ r → g ∈ K := by
  let : ProperSpace R.pSpace := FiniteDimensional.proper ℝ _
  let : CompactSpace R.maximalCompact := isCompact_iff_compactSpace.mp R.isCompact_maximalCompact
  obtain ⟨C,hC,h⟩ := R.exists_norm_le_mul_cartanLength_exp
    (ContinuousLinearMap.id ℝ R.pSpace) (fun _ _ h => h)
  obtain ⟨e,he⟩ := (cartanDecomposition A G R).1
  refine ⟨_, (isCompact_univ.prod (isCompact_closedBall (0 : R.pSpace) (C * r))).image
    e.continuous, fun g hg => ?_⟩
  obtain ⟨⟨k,X⟩,rfl⟩ := e.surjective g
  refine ⟨(k,X), Set.mk_mem_prod (mem_univ _) ?_, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  apply (h X).trans
  apply mul_le_mul_of_nonneg_left _ hC.le
  rw [he, cartanMap_apply] at hg
  simpa using (R.cartanLength_mul_exp_mul k 1 X).symm.trans_le (by simpa using hg)

private theorem length_restrict (hI : R.IsInnerType) (g : R.zeroGroup) :
    (R.zeroReductive hI).cartanLength g = R.cartanLength (g : G) := by
  let S := R.zeroReductive hI
  obtain ⟨e,he⟩ := (cartanDecomposition A _ S).1
  obtain ⟨⟨k,X⟩,rfl⟩ := e.surjective g
  let k' : R.maximalCompact := ⟨(k : R.zeroGroup), by
    change (k : R.zeroGroup) ∈ R.maximalCompact.subgroupOf R.zeroGroup
    exact (congrArg (fun H : Subgroup R.zeroGroup => (k : R.zeroGroup) ∈ H)
      (R.zeroReductive_maximalCompact hI)).mp k.property⟩
  let X' : R.pSpace := ⟨R.zeroLieInclusion hI X, R.mem_pSpace.mpr (S.mem_pSpace.mp X.property)⟩
  have he' : (S.cartanMap (k,X) : G) = R.cartanMap (k',X') := by
    rw [cartanMap_apply, Subgroup.coe_mul, R.coe_exp_zeroReductive, cartanMap_apply]
  rw [he, he', cartanLength_cartanMap, cartanLength_cartanMap]
  rfl

private theorem compact_truncation (hI : R.IsInnerType) {C : Set R.zeroGroup}
    (hC : C ⊆ V) (hK : IsCompact C) (r : ℝ) :
    ∃ K : Set R.zeroGroup, IsCompact K ∧ ∀ y ∈ C, ∀ x ∉ K,
      r ≤ R.cartanLength ((x⁻¹ * y * x : R.zeroGroup) : G) := by
  let S := R.zeroReductive hI
  have hz (y : R.zeroGroup) (hy : y ∈ C) :
      IsCompact (Subgroup.centralizer ({y} : Set R.zeroGroup) : Set R.zeroGroup) := by
    rw [Subtype.isCompact_iff]
    convert (hC hy).2 using 1
    ext x
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ⟨Subgroup.mem_centralizer_singleton_iff.mpr
        (congrArg Subtype.val (Subgroup.mem_centralizer_singleton_iff.mp ha)), a.property⟩
    · rintro ⟨hx,hx'⟩
      exact ⟨⟨x,hx'⟩, Subgroup.mem_centralizer_singleton_iff.mpr
        (Subtype.ext (Subgroup.mem_centralizer_singleton_iff.mp hx)), rfl⟩
  obtain ⟨B,hB,h⟩ := compactCentralizerLength S C hK hz
  obtain ⟨K,hK',hk⟩ := S.length_compact_bound (B * (1 + r))
  refine ⟨K,hK',fun y hy x hx => ?_⟩
  by_contra! hlt
  apply hx
  apply hk
  refine (h y hy x).trans (mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) hB.le)
  exact (R.length_restrict hI _).trans_le hlt.le

private theorem weight_shift (d : R.IwasawaCoordinates) (r : ℝ) (g : R.zeroGroup) :
    R.ellipticWeight d (r+1) g = R.ellipticWeight d r g / (1 + R.cartanLength (g : G)) := by
  have hp := R.cartanLength_nonneg (g : G)
  unfold ellipticWeight
  rw [neg_add, Real.rpow_add (by linarith : 0 < 1 + R.cartanLength (g : G)),
    Real.rpow_neg_one, div_eq_mul_inv, mul_assoc]

private theorem continuous_on_compact_family (hI : R.IsInnerType) (d : R.IwasawaCoordinates)
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] {r : ℝ} (hr : 0 ≤ r)
    (hi : ∀ y ∈ V, Integrable (fun x => R.ellipticWeight d r (x⁻¹ * y * x)) μ)
    (f : R.zeroGroup → ℂ) (hf : Continuous f)
    (hn : ∀ s : ℝ, 0 ≤ s → HarishChandraSchwartz.nu
      (fun g : R.zeroGroup => sphericalXi d (g : G))
      (fun g : R.zeroGroup => R.cartanLength (g : G)) s f < ⊤)
    {C : Set R.zeroGroup} (hC : C ⊆ V) (hK : IsCompact C)
    (M : ℝ) (hM : ∀ y ∈ C, (∫ x, R.ellipticWeight d r (x⁻¹ * y * x) ∂μ) ≤ M) :
    ContinuousOn (fun y => ∫ x, f (x⁻¹ * y * x) ∂μ) C := by
  let := R.t2Space
  let := R.secondCountableTopology_zeroGroup
  let := R.locallyCompactSpace_zeroGroup
  let F (y x : R.zeroGroup) := f (x⁻¹ * y * x)
  let W (y x : R.zeroGroup) := R.ellipticWeight d r (x⁻¹ * y * x)
  let c (s : ℝ) := (HarishChandraSchwartz.nu (fun g : R.zeroGroup => sphericalXi d (g : G))
    (fun g : R.zeroGroup => R.cartanLength (g : G)) s f).toReal
  have hc (s) : 0 ≤ c s := ENNReal.toReal_nonneg
  have hbound (s : ℝ) (hs : 0 ≤ s) (g : R.zeroGroup) : ‖f g‖ ≤ c s * R.ellipticWeight d s g :=
    HarishChandraSchwartz.norm_le_of_nu (fun a : R.zeroGroup => sphericalXi_pos d (a : G))
      (fun a : R.zeroGroup => R.cartanLength_nonneg (a : G)) (hn s hs).ne g
  have hFc : Continuous F.uncurry := by unfold F Function.uncurry; fun_prop
  have hFi (y) (hy : y ∈ C) : Integrable (F y) μ := by
    apply ((hi y (hC hy)).const_mul (c r)).mono' (by
      exact (hFc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    exact ae_of_all _ (fun x => hbound r hr (x⁻¹ * y * x))
  apply continuousOn_of_uniform_approx_of_continuousOn
  intro u hu
  obtain ⟨ε,hε,hεu⟩ := Metric.mem_uniformity_dist.mp hu
  let N := c (r+1) * max M 0 / ε
  have hN : 0 ≤ N := div_nonneg (mul_nonneg (hc _) (le_max_right ..)) hε.le
  have hN' : 0 < 1 + N := by linarith
  obtain ⟨K,hKc,hout⟩ := R.compact_truncation hI hC hK N
  refine ⟨fun y => ∫ x in K, F y x ∂μ,
    (continuous_parametric_integral_of_continuous hFc hKc).continuousOn, fun y hy => ?_⟩
  apply hεu
  change dist (∫ x, F y x ∂μ) (∫ x in K, F y x ∂μ) < ε
  rw [dist_eq_norm, ← setIntegral_compl hKc.measurableSet (hFi y hy)]
  have hw : Integrable (W y) μ := hi y (hC hy)
  have hpos : 0 ≤ᵐ[μ] W y := ae_of_all _ fun x => R.weight_nonneg d r _
  have hd : 0 ≤ c (r+1) / (1 + N) := div_nonneg (hc _) hN'.le
  calc
    _ ≤ ∫ x in Kᶜ, (c (r+1) / (1 + N)) * W y x ∂μ := by
      apply norm_integral_le_of_norm_le (hw.integrableOn.const_mul _)
      filter_upwards [ae_restrict_mem hKc.measurableSet.compl] with x hx
      apply (hbound (r+1) (by linarith) (x⁻¹ * y * x)).trans
      rw [R.weight_shift, div_mul_eq_mul_div, mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ (hc _)
      exact div_le_div_of_nonneg_left (R.weight_nonneg d r _) hN'
        (add_le_add_right (hout y hy x hx) _)
    _ ≤ c (r+1) / (1 + N) * max M 0 := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left ((setIntegral_le_integral hw hpos).trans
        ((hM y hy).trans (le_max_left ..))) hd
    _ < ε := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hN']
      have hn' : N * ε = c (r+1) * max M 0 := div_mul_cancel₀ _ hε.ne'
      linarith

end Langlands.RealReductive.RealReductiveGroup

namespace Langlands.RealReductive

/-- Uniform temperedness on compactly supported tests suffices for weight convergence,
compact bounds and continuity of elliptic regular conjugation integrals. -/
theorem ellipticOrbitalWeightReduction {A : Type*} [Ring A] [Algebra ℝ A]
    [FiniteDimensional ℝ A] [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (R : RealReductiveGroup A G) :
    EllipticOrbitalWeightReductionStatement R := by
  intro hT hI d μ hμ
  let := R.secondCountableTopology_zeroGroup
  obtain ⟨r, hr, hi, hb⟩ := R.weight_estimate hT hI d μ
  refine ⟨⟨r,hr,hi,hb⟩, fun f hf hn => ?_⟩
  rw [continuousOn_iff_continuous_domRestrict, CompactlyCoherentSpace.isCoherentWith.continuous_iff]
  intro K hK
  have hC : Subtype.val '' K ⊆ {y : R.zeroGroup | R.IsEllipticRegular (y : G)} := by
    rintro _ ⟨y, -, rfl⟩
    exact y.property
  obtain ⟨M,hM⟩ := hb _ hC (hK.image continuous_subtype_val)
  exact (R.continuous_on_compact_family hI d μ hr hi f hf hn hC (hK.image continuous_subtype_val)
    M hM).comp continuous_subtype_val.continuousOn (mapsTo_image _ _)

end Langlands.RealReductive
