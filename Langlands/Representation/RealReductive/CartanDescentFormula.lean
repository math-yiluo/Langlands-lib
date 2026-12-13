import Langlands.Representation.RealReductive.CartanDescentAveraging

/-! # Descent of integrals on homogeneous spaces -/

noncomputable section

set_option autoImplicit false

open MeasureTheory MeasureTheory.Measure Topology Set Filter Function
open scoped Pointwise ENNReal

namespace Langlands.QuotientIntegration

variable {G : Type*} [Group G] {H L : Subgroup G}

private abbrev descentInclusion (H L : Subgroup G) : H.subgroupOf L →* G :=
  L.subtype.comp (H.subgroupOf L).subtype

private theorem mem_descentInclusion {x : G} (hx : x ∈ H) (hy : x ∈ L) :
    x ∈ (descentInclusion H L).range := ⟨⟨⟨x,hy⟩,hx⟩,rfl⟩

variable [TopologicalSpace G]

private theorem descentInclusion_closed (hH : IsClosed (H : Set G)) (hL : IsClosed (L : Set G)) :
    IsClosedEmbedding (descentInclusion H L) :=
  hL.isClosedEmbedding_subtypeVal.comp (hH.preimage continuous_subtype_val).isClosedEmbedding_subtypeVal

variable [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace H] [BorelSpace H] [MeasurableSpace L] [BorelSpace L]
  [MeasurableSpace (H.subgroupOf L)] [BorelSpace (H.subgroupOf L)]
  [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
  [MeasurableSpace (LeftQuotient (H.subgroupOf L))] [BorelSpace (LeftQuotient (H.subgroupOf L))]

variable (hH : IsClosed (H : Set G)) (hL : IsClosed (L : Set G))
  (μ : Measure G) [μ.IsHaarMeasure] (α : Measure H) [α.IsHaarMeasure] [α.IsMulRightInvariant]
  (δ : Measure L) [δ.IsHaarMeasure] [δ.IsMulRightInvariant]
  (β : Measure (H.subgroupOf L)) [β.IsHaarMeasure] [β.IsMulRightInvariant]

include hH hL in
omit [MeasurableSpace G] [BorelSpace G] [MeasurableSpace L] [BorelSpace L]
  [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
  [MeasurableSpace (LeftQuotient (H.subgroupOf L))] [BorelSpace (LeftQuotient (H.subgroupOf L))]
  [α.IsMulRightInvariant] in
private theorem exists_descent_scale
    (hrep : ∃ K : Set H, IsCompact K ∧ ∀ x : H, ∃ b ∈ K, (x : G) * (b : G)⁻¹ ∈ L) :
    ∃ c : ℝ, 0 < c ∧ ∀ ρ : G → ℂ, Continuous ρ → HasCompactSupport ρ → ∀ x : G,
      (∀ h : H, (∫ b, ρ (descentInclusion H L b * (h.val * x)) ∂β) = 1) →
        (∫ h : H, ρ (h.val * x) ∂α) = (c : ℂ) := by
  let : LocallyCompactSpace H := hH.locallyCompactSpace
  let : SecondCountableTopology H := TopologicalSpace.Subtype.secondCountableTopology (H : Set G)

  let : LocallyCompactSpace (H.subgroupOf L) := (descentInclusion_closed hH hL).locallyCompactSpace
  let : SecondCountableTopology (H.subgroupOf L) := (descentInclusion_closed hH hL).isEmbedding.secondCountableTopology
  let i : H.subgroupOf L →* H := (descentInclusion H L).codRestrict H (fun b => b.property)
  have hi : IsClosedEmbedding i := IsClosedEmbedding.of_comp
    (IsEmbedding.subtypeVal (p := fun g : G => g ∈ H)) (descentInclusion_closed hH hL)
  obtain ⟨K,hK,hrep⟩ := hrep
  obtain ⟨θ,hθ,hθs,hθp,hθn⟩ := exists_descent_weight hi β hK
  have hn (h : H) : (∫ b, θ (i b * h) ∂β) = 1 := by
    obtain ⟨k,hk,hkL⟩ := hrep h
    exact hθn _ ⟨k,hk,⟨⟨⟨_,hkL⟩, (h * k⁻¹ : H).property⟩, rfl⟩⟩
  have hne : ∃ h, θ h ≠ 0 := by
    by_contra! h
    simpa [h] using hn 1
  obtain ⟨h,hh⟩ := hne
  refine ⟨∫ z, θ z ∂α, hθ.integral_pos_of_hasCompactSupport_nonneg_nonzero hθs hθp hh, ?_⟩
  intro ρ hc hs x hx
  let F := fun h : H => ρ (h.val * x)
  have hF : Continuous F := hc.comp (continuous_subtype_val.mul_const _)
  have hFs := hasCompactSupport_subgroup_mul_of_hasCompactSupport H hH ρ hs x
  obtain ⟨_,_,h1,h2⟩ := descent_correlation hi β α (w := fun h => (θ h : ℂ))
    (Complex.continuous_ofReal.comp hθ) (hθs.comp_left Complex.ofReal_zero) hF hFs
  have he (h : H) : (∫ b, F (i b * h) ∂β) = 1 := by
    simp only [F, Subgroup.coe_mul, mul_assoc]
    exact hx h
  have ht (h : H) : (∫ b, (θ (i b * h) : ℂ) ∂β) = 1 := by
    rw [integral_complex_ofReal, hn, Complex.ofReal_one]
  have h3 := h2.symm.trans h1
  simp only [he, ht, mul_one] at h3
  rw [integral_complex_ofReal] at h3
  exact h3

include hH hL in
omit [BorelSpace (LeftQuotient H)] [BorelSpace (LeftQuotient (H.subgroupOf L))]
  [α.IsHaarMeasure] in
private theorem descent_identity {ν : Measure (LeftQuotient H)}
    (hν : IsCompatible H μ α ν) {η : Measure (LeftQuotient (H.subgroupOf L))}
    (hη : IsCompatible (H.subgroupOf L) δ β η)
    {c : ℝ} (hc : ∀ ρ : G → ℂ, Continuous ρ → HasCompactSupport ρ → ∀ x : G,
      (∀ h : H, (∫ b, ρ (descentInclusion H L b * (h.val * x)) ∂β) = 1) →
        (∫ h : H, ρ (h.val * x) ∂α) = (c : ℂ))
    (P : G → ℂ) (hP : Continuous P) (hi : ∀ h : H, ∀ x : G, P (h.val * x) = P x)
    {K : Set G} (hK : IsCompact K) (hk : ∀ x, P x ≠ 0 → ∃ k ∈ K, x * k⁻¹ ∈ H)
    {D : Set H} (hD : IsCompact D) (hd : ∀ x : H, ∃ d ∈ D, (x : G) * (d : G)⁻¹ ∈ L)
    (w : G → ℂ) (hw : Continuous w) (hws : HasCompactSupport w)
    (hn : ∀ x, P x ≠ 0 → (∫ l : L, w (l.val * x) ∂δ) = 1) :
    (∫ q, ∫ x, w x * P ((q.out : G) * x) ∂μ ∂η) =
      (c : ℂ) * ∫ q, descend H P hi q ∂ν := by
  let : LocallyCompactSpace L := hL.locallyCompactSpace
  let : SecondCountableTopology L := TopologicalSpace.Subtype.secondCountableTopology (L : Set G)
  obtain ⟨r,hr,hrs,_,hrn⟩ := exists_descent_weight (descentInclusion_closed hH hL) β
    ((hD.image (continuous_subtype_val : Continuous (Subtype.val : H → G))).mul hK)
  let ρ := fun x => (r x : ℂ)
  have hρ : Continuous ρ := Complex.continuous_ofReal.comp hr
  have hρs : HasCompactSupport ρ := hrs.comp_left Complex.ofReal_zero
  have hρn (x : G) (hx : P x ≠ 0) : (∫ b, ρ (descentInclusion H L b * x) ∂β) = 1 := by
    unfold ρ
    rw [integral_complex_ofReal, hrn, Complex.ofReal_one]
    obtain ⟨k,hk,hxk⟩ := hk x hx
    obtain ⟨d,hd,hl⟩ := hd ⟨_,hxk⟩
    refine ⟨d.val * k,mul_mem_mul (mem_image_of_mem _ hd) hk,?_⟩
    rw [mul_inv_rev, ← mul_assoc]
    exact mem_descentInclusion (H.mul_mem hxk (H.inv_mem d.property)) hl
  let F := fun x => ρ x * P x
  have hF : Continuous F := hρ.mul hP
  have hFs : HasCompactSupport F := hρs.mul_right
  have hq : quotientAverage H α F = fun q => (c : ℂ) * descend H P hi q := by
    funext q
    induction q using Quotient.inductionOn with
    | h x =>
      rw [quotientAverage_mk,descend_mk]
      simp only [F,hi,integral_mul_const]
      by_cases hx : P x = 0
      · simp [hx]
      · rw [hc ρ hρ hρs x (fun h => hρn _ (by rw [hi]; exact hx))]
  have hq' (x : G) : (∫ b, F (descentInclusion H L b * x) ∂β) = P x := by
    have he (b : H.subgroupOf L) : P (descentInclusion H L b * x) = P x :=
      hi ⟨_,b.property⟩ x
    simp only [F, he, integral_mul_const]
    by_cases hx : P x = 0
    · simp [hx]
    · rw [hρn x hx, one_mul]
  let g := fun l : L => ∫ x, w x * F (l.val * x) ∂μ
  obtain ⟨hg,hgs,_,hg'⟩ := descent_correlation (j := L.subtype) hL.isClosedEmbedding_subtypeVal
    δ μ hw hws hF hFs
  have hqL (l : L) : quotientAverage (H.subgroupOf L) β g (leftQuotientMap _ l) =
      ∫ x, w x * P (l.val * x) ∂μ := by
    let j := descentInclusion H L
    let f := fun b x => w x * F (j b * (l.val * x))
    have hf : Continuous (uncurry f) := (hw.comp continuous_snd).mul (hF.comp
      (((descentInclusion_closed hH hL).continuous.comp continuous_fst).mul
        (continuous_const.mul continuous_snd)))
    have hfs : HasCompactSupport (uncurry f) := by
      refine HasCompactSupport.intro (((descentInclusion_closed hH hL).isCompact_preimage
        (hFs.mul (hws.image (continuous_const.mul continuous_id :
          Continuous (fun x : G => l.val * x))).inv)).prod hws) ?_
      intro p hp
      by_cases hx : p.2 ∈ tsupport w
      · have hy : j p.1 * (l.val * p.2) ∉ tsupport F := by
          intro hy
          have he : l.val * p.2 ∈ (fun x => l.val * x) '' tsupport w := mem_image_of_mem _ hx
          exact hp ⟨⟨_,hy,(l.val * p.2)⁻¹,by rw [Set.mem_inv,inv_inv]; exact he,mul_inv_cancel_right _ _⟩,hx⟩
        simp [uncurry,f,image_eq_zero_of_notMem_tsupport hy]
      · simp [uncurry,f,image_eq_zero_of_notMem_tsupport hx]
    have he (b : H.subgroupOf L) : g (b.val * l) = ∫ x, f b x ∂μ := by
      simp only [g,Subgroup.coe_mul,mul_assoc]
      rfl
    rw [leftQuotientMap_apply,quotientAverage_mk]
    simp only [he]
    rw [integral_integral_swap_of_hasCompactSupport hf hfs]
    simp only [f,j,integral_const_mul,hq']
  have he (q : LeftQuotient (H.subgroupOf L)) :
      (∫ x, w x * P ((q.out : G) * x) ∂μ) = quotientAverage (H.subgroupOf L) β g q := by
    rw [← hqL q.out, leftQuotientMap_apply, Quotient.out_eq]
  simp_rw [he]
  rw [hη.integral_formula g hg hgs, ← integral_const_mul, ← hq, hν.integral_formula F hF hFs]
  refine hg'.trans (integral_congr_ae (Eventually.of_forall fun x => ?_))
  by_cases hx : P x = 0
  · simp [F,hx]
  · simp [hn x hx]

include hH hL in
omit [BorelSpace (LeftQuotient H)] in
/-- Compare the quotient by `H` with the quotient of `L` by its intersection with `H`.
The measure in the conclusion works simultaneously for every transverse weight and test. -/
theorem exists_descent_quotient {ν : Measure (LeftQuotient H)} (hν : IsCompatible H μ α ν)
    (hcomm : ∀ x y : G, x ∈ H → y ∈ H → Commute x y)
    (hrep : ∃ K : Set H, IsCompact K ∧ ∀ x : H, ∃ b ∈ K, (x : G) * (b : G)⁻¹ ∈ L) :
    ∃ η : Measure (LeftQuotient (H.subgroupOf L)),
      (η ≠ 0 ∧ IsFiniteMeasureOnCompacts η ∧ ∀ l : L,
        MeasurePreserving (rightTranslate (H.subgroupOf L) l) η η) ∧
      ∀ P : G → ℂ, Continuous P → ∀ hi : ∀ h : H, ∀ x : G, P (h.val * x) = P x,
        (∃ K : Set G, IsCompact K ∧ ∀ x, P x ≠ 0 → ∃ k ∈ K, x * k⁻¹ ∈ H) →
        ∀ w : G → ℂ, Continuous w → HasCompactSupport w →
        (∀ x, P x ≠ 0 → (∫ l : L, w (l.val * x) ∂δ) = 1) →
        (∫ q, descend H P hi q ∂ν) = ∫ q, ∫ x, w x * P ((q.out : G) * x) ∂μ ∂η := by
  let : LocallyCompactSpace L := hL.locallyCompactSpace
  let : SecondCountableTopology L := TopologicalSpace.Subtype.secondCountableTopology (L : Set G)
  let : LocallyCompactSpace (H.subgroupOf L) := (descentInclusion_closed hH hL).locallyCompactSpace
  let : SecondCountableTopology (H.subgroupOf L) :=
    (descentInclusion_closed hH hL).isEmbedding.secondCountableTopology
  have : δ.Regular := descent_regular _
  let τ : Measure (H.subgroupOf L) := Measure.haar
  have : τ.IsMulRightInvariant := by
    constructor
    intro b
    have he : (fun a => a * b) = (fun a => b * a) := by
      funext a
      exact Subtype.ext (Subtype.ext (hcomm _ _ a.property b.property).eq)
    rw [he, map_mul_left_eq_self]
  have : τ.Regular := descent_regular _
  obtain ⟨η,hη⟩ := compatibleMeasureExists (H.subgroupOf L)
    (hH.preimage continuous_subtype_val) δ τ
  obtain ⟨c,hc,hn⟩ := exists_descent_scale hH hL α τ hrep
  let r := ENNReal.ofReal c⁻¹
  have : IsFiniteMeasureOnCompacts η := hη.regular.toIsFiniteMeasureOnCompacts
  refine ⟨r • η, ⟨?_, IsFiniteMeasureOnCompacts.smul η ENNReal.ofReal_ne_top, ?_⟩, ?_⟩
  · apply Measure.measure_univ_ne_zero.mp
    rw [Measure.smul_apply, smul_eq_mul]
    exact mul_ne_zero (ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr hc))
      (Measure.measure_univ_ne_zero.mpr hη.nonzero)
  · intro l
    exact ⟨(hη.right_invariant l).measurable, by rw [Measure.map_smul _ (hη.right_invariant l).measurable.aemeasurable,(hη.right_invariant l).map_eq]⟩
  · rintro P hP hi ⟨K,hK,hk⟩ w hw hws hw1
    obtain ⟨D,hD,hd⟩ := hrep
    rw [integral_smul_measure, descent_identity hH hL μ α δ τ hν hη hn P hP hi hK hk hD hd w hw hws hw1,
      Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, ENNReal.toReal_ofReal (inv_pos.mpr hc).le,
      inv_mul_cancel₀ hc.ne', Complex.ofReal_one, one_mul]

end Langlands.QuotientIntegration
