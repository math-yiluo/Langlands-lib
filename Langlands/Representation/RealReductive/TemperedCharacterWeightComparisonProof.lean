import Langlands.Representation.RealReductive.CartanConjugationSections
import Langlands.Representation.RealReductive.TemperedCharacterWeightComparisonStatement
import Langlands.Representation.RealReductive.CartanLengthGeometry
import Langlands.Representation.RealReductive.CompactCentreTemperedProof
import Langlands.Representation.RealReductive.DiscreteSeriesRegularCharacterReductionProof
import Langlands.Representation.RealReductive.RegularHaar
import Langlands.Representation.RealReductive.SphericalFunctionProduct
import Langlands.Representation.RealReductive.ZeroReductiveRegularCharacter

noncomputable section

open MeasureTheory
open scoped ENNReal

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G)

/-- The length on the norm-one group is the restriction of the ambient length. -/
theorem cartanLength_zeroReductive (hI : R.IsInnerType) (g : R.zeroGroup) :
    (R.zeroReductive hI).cartanLength g = R.cartanLength (g : G) := by
  let S := R.zeroReductive hI
  obtain ⟨e, he⟩ := (cartanDecomposition A R.zeroGroup S).1
  obtain ⟨⟨k, X⟩, rfl⟩ := e.surjective g
  let k' : R.maximalCompact := ⟨(k : R.zeroGroup),
    (R.mem_maximalCompact_zeroReductive_iff hI k).mp k.property⟩
  let X' : R.pSpace := ⟨R.zeroLieInclusion hI X, R.mem_pSpace.mpr (S.mem_pSpace.mp X.property)⟩
  have h : (S.cartanMap (k, X) : G) = R.cartanMap (k', X') := by
    rw [S.cartanMap_apply, R.cartanMap_apply, Subgroup.coe_mul, R.coe_exp_zeroReductive]
  change S.cartanLength (e (k, X)) = _
  rw [show e (k, X) = S.cartanMap (k, X) from congrFun he _, h,
    S.cartanLength_cartanMap, R.cartanLength_cartanMap]
  rfl

variable [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]

theorem isRegularCharacterFunction_restrict_zeroGroup (hI : R.IsInnerType)
    [MeasurableSpace (R.zeroReductive hI).zeroGroup] [BorelSpace (R.zeroReductive hI).zeroGroup]
    {μ : Measure R.zeroGroup} {μ₀ : Measure (R.zeroReductive hI).zeroGroup}
    (hmap : μ₀.map Subtype.val = μ) {π : HilbertRepresentation.{v, w} G}
    {χ : R.splitComponent →* ℂˣ} (hχ : Continuous fun a => (χ a : ℂ))
    {Θ : R.zeroGroup → ℂ} (hΘ : IsRegularCharacterFunction π χ μ Θ) :
    IsRegularCharacterFunction (π.restrict R.zeroGroup) 1 μ₀ (Θ ∘ Subtype.val) := by
  subst μ
  have hm := R.measurableEmbedding_zeroGroup_val hI
  refine ⟨hΘ.1.comp continuous_subtype_val.continuousOn (fun g hg =>
    (R.isRegular_zeroReductive_iff hI g).mp hg), ?_, ?_⟩
  · intro f hf
    obtain ⟨F, hF, -⟩ := R.existsUnique_restrict_eq hI χ hχ ⟨f, hf⟩
    change (fun g : R.zeroGroup => F.val (g : G)) = f at hF
    subst f
    exact hm.integrable_map_iff.mp (hΘ.2.1 _ F.property)
  · intro f hf
    obtain ⟨F, hF, -⟩ := R.existsUnique_restrict_eq hI χ hχ ⟨f, hf⟩
    change (fun g : R.zeroGroup => F.val (g : G)) = f at hF
    subst f
    have ht := hΘ.2.2 _ F.property
    rw [hm.integral_map, R.hasTraceOn_restrict_iff hI] at ht
    exact ht

private theorem basicInequality_on_zeroGroup (hI : R.IsInnerType)
    (hBasic : ∀ [MeasurableSpace (R.zeroReductive hI).zeroGroup]
      [BorelSpace (R.zeroReductive hI).zeroGroup],
      TemperedCharacterBasicInequalityStatement.{u,v,w} (R.zeroReductive hI))
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] (π : HilbertRepresentation.{v,w} G)
    (χ : R.splitComponent →* ℂˣ) (Θ : R.zeroGroup → ℂ)
    (hIrr : π.IsIrreducible) (hTemp : IsTempered R π μ)
    (hAct : ∀ (a : R.splitComponent) (x : π.Space), π.action (a : G) x = (χ a : ℂ)⁻¹ • x)
    (hΘ : IsRegularCharacterFunction π χ μ Θ) :
    ∃ C b : ℝ, 0 ≤ C ∧ 0 ≤ b ∧ ∀ x : R.zeroGroup, R.IsRegular (x : G) →
      Real.sqrt |R.weylDiscriminant (x : G)| * ‖Θ x‖ ≤ C * (1 + R.cartanLength (x : G)) ^ b := by
  let S := R.zeroReductive hI
  let : MeasurableSpace S.zeroGroup := borel _
  let : BorelSpace S.zeroGroup := ⟨rfl⟩
  let e := S.fullSliceEquiv (R.zeroGroup_zeroReductive hI)
  let μ₀ : Measure S.zeroGroup := μ.map e.symm
  have hμ₀ : μ₀.IsHaarMeasure := e.symm.isHaarMeasure_map μ
  have hmap : μ₀.map (Subtype.val : S.zeroGroup → R.zeroGroup) = μ := by
    change (μ.map e.symm).map e = μ
    have he : Measurable (e : S.zeroGroup → R.zeroGroup) := e.continuous.measurable
    have he' : Measurable (e.symm : R.zeroGroup → S.zeroGroup) := e.symm.continuous.measurable
    rw [Measure.map_map he he',
      show e ∘ e.symm = id from funext e.apply_symm_apply, Measure.map_id]
  let : Nontrivial π.Space := hIrr.1
  have hχ := continuous_splitCharacter_of_action π χ hAct
  have ht := ((compactCentreTempered A G R hI π).2 μ μ₀ hmap).1.mp hTemp
  have hirr := (R.isIrreducible_iff_restrict hI χ π hAct).mp hIrr
  have hreg := R.isRegularCharacterFunction_restrict_zeroGroup hI hmap hχ hΘ
  obtain ⟨C, b, hC, hb, h⟩ := hBasic (R.zeroReductive_isInnerType hI)
    (R.zeroGroup_zeroReductive hI) μ₀ hμ₀ _ _ hirr ht hreg
  refine ⟨C, b, hC, hb, fun x hx => ?_⟩
  have he : (e (e.symm x) : R.zeroGroup) = x := e.apply_symm_apply x
  change (e.symm x).val = x at he
  have hr : S.IsRegular (e.symm x).val := by
    rw [he]
    exact (R.isRegular_zeroReductive_iff hI x).mpr hx
  have hx' := h (e.symm x) hr
  rw [Function.comp_apply, he, R.weylDiscriminant_zeroReductive, R.cartanLength_zeroReductive] at hx'
  exact hx'

variable {R}

private def xiWeightReal (d : R.IwasawaCoordinates) (r : ℝ) (x : R.zeroGroup) : ℝ :=
  sphericalXi d (x : G) * (1 + R.cartanLength (x : G)) ^ (-r)

omit [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup] in
private theorem xiWeightReal_pos (d : R.IwasawaCoordinates) (r : ℝ) (x : R.zeroGroup) :
    0 < xiWeightReal d r x :=
  mul_pos (sphericalXi_pos d _) (Real.rpow_pos_of_pos
    (add_pos_of_pos_of_nonneg zero_lt_one (R.cartanLength_nonneg _)) _)

omit [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup] in
private theorem continuous_xiWeightReal (d : R.IwasawaCoordinates) (r : ℝ) :
    Continuous (xiWeightReal d r) := by
  refine ((continuous_sphericalXi d).comp continuous_subtype_val).mul ?_
  apply (continuous_const.add (R.continuous_cartanLength_of_traceForm.comp
    continuous_subtype_val)).rpow_const
  exact fun x => Or.inl (add_pos_of_pos_of_nonneg zero_lt_one (R.cartanLength_nonneg _)).ne'

private def discrWeight (d : R.IwasawaCoordinates) (r : ℝ) (x : R.zeroGroup) : ℝ≥0∞ :=
  ENNReal.ofReal (xiWeightReal d r x) *
    (ENNReal.ofReal (Real.sqrt |R.weylDiscriminant (x : G)|))⁻¹

private theorem measurable_discrWeight (d : R.IwasawaCoordinates) (r : ℝ) :
    Measurable (discrWeight d r) :=
  (continuous_xiWeightReal d r).measurable.ennreal_ofReal.mul
    ((R.continuous_weylDiscriminant.comp continuous_subtype_val).abs.sqrt.measurable.ennreal_ofReal.inv)

omit [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup] in
private theorem norm_le_discrWeight (d : R.IwasawaCoordinates) (x : R.zeroGroup)
    (hx : R.IsRegular (x : G)) (z : ℂ) (r b C : ℝ)
    (h : Real.sqrt |R.weylDiscriminant (x : G)| * ‖z‖ ≤ C * (1 + R.cartanLength (x : G)) ^ b) :
    ‖z * (xiWeightReal d (r + b) x : ℂ)‖ ≤ C * (discrWeight d r x).toReal := by
  have hD : 0 < Real.sqrt |R.weylDiscriminant (x : G)| := Real.sqrt_pos.2 (abs_pos.2 hx)
  have hbase := add_pos_of_pos_of_nonneg zero_lt_one (R.cartanLength_nonneg (x : G))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (xiWeightReal_pos _ _ _),
    discrWeight, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (xiWeightReal_pos _ _ _).le, ENNReal.toReal_ofReal hD.le]
  calc
    _ = (Real.sqrt |R.weylDiscriminant (x : G)| * ‖z‖) *
        (xiWeightReal d (r + b) x * (Real.sqrt |R.weylDiscriminant (x : G)|)⁻¹) := by
      field_simp
    _ ≤ C * (1 + R.cartanLength (x : G)) ^ b *
        (xiWeightReal d (r + b) x * (Real.sqrt |R.weylDiscriminant (x : G)|)⁻¹) :=
      mul_le_mul_of_nonneg_right h (mul_nonneg (xiWeightReal_pos _ _ _).le (inv_nonneg.mpr hD.le))
    _ = _ := by
      have hp : (1 + R.cartanLength (x : G)) ^ b * (1 + R.cartanLength (x : G)) ^ (-(r + b)) =
          (1 + R.cartanLength (x : G)) ^ (-r) := by
        rw [← Real.rpow_add hbase, show b + -(r + b) = -r by ring]
      unfold xiWeightReal
      rw [← hp]
      ring

/-- The weighted reciprocal Weyl denominator estimate and the basic inequality on the norm-one group imply
weighted character integrability for groups of inner type. -/
theorem temperedCharacterWeightComparison : TemperedCharacterWeightComparisonStatement.{u,v,w} R := by
  intro hD hBasic hI d μ hμ π χ Θ hIrr hTemp hAct hΘ
  have hAct' : ∀ (a : R.splitComponent) (x : π.Space), π.action (a : G) x = (χ a : ℂ)⁻¹ • x := by
    simpa only [Units.val_inv_eq_inv_val] using hAct
  obtain ⟨C, b, _, hb, h⟩ := R.basicInequality_on_zeroGroup hI (hBasic hI) μ π χ Θ hIrr hTemp hAct' hΘ
  obtain ⟨r, hr, hfin⟩ := hD hI d μ hμ
  change (∫⁻ x, discrWeight d r x ∂μ) < ∞ at hfin
  have hreg : ∀ᵐ x : R.zeroGroup ∂μ, R.IsRegular (x : G) := by
    filter_upwards [ae_lt_top (measurable_discrWeight d r) hfin.ne] with x hx
    intro hx0
    apply hx.ne
    rw [discrWeight, hx0, abs_zero, Real.sqrt_zero, ENNReal.ofReal_zero, ENNReal.inv_zero,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (xiWeightReal_pos d r x)).ne']
  have hmeas : AEStronglyMeasurable Θ μ := by
    have he : μ.restrict {x : R.zeroGroup | R.IsRegular (x : G)} = μ :=
      Measure.restrict_eq_self_of_ae_mem hreg
    rw [← he]
    exact hΘ.1.aestronglyMeasurable R.isOpen_regularZeroGroup.measurableSet
  have hint := integrable_toReal_of_lintegral_ne_top
    (measurable_discrWeight d r).aemeasurable hfin.ne
  refine ⟨r + b, add_nonneg hr hb, (hint.const_mul C).mono' ?_ ?_⟩
  · exact hmeas.mul (Complex.continuous_ofReal.comp (continuous_xiWeightReal d (r + b))).aestronglyMeasurable
  · filter_upwards [hreg] with x hx
    exact norm_le_discrWeight d x hx (Θ x) r b C (h x hx)

end Langlands.RealReductive.RealReductiveGroup
