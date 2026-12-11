import Langlands.Analysis.HilbertSumTraceProof
import Langlands.Representation.RealReductive.DiscreteSeriesIdentityComponentConstituent
import Langlands.Representation.RealReductive.FullSliceRegularCharacter
import Langlands.Representation.RealReductive.IdentityComponentTestFunction
import Langlands.Representation.RealReductive.ZeroGroupTestFunction
import Langlands.Representation.RealReductive.ZeroReductiveRegularCharacter

noncomputable section

open Langlands.Analysis.OperatorIdeals MeasureTheory
open scoped ContDiff Manifold

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

local notation "H" => Subgroup.connectedComponentOfOne R.zeroGroup

/-- Extend a test on the identity component of `⁰G` by zero on `⁰G` and then
by split covariance on `G`. -/
def extendZeroGroupIdentityComponentTest (hI : R.IsInnerType) {χ : R.splitComponent →* ℂˣ}
    (hχ : Continuous χ) (f : TestFunction (R.zeroReductive hI).identityComponent 1) :
    TestFunction R χ := by
  let R₀ := R.zeroReductive hI
  let S := R₀.identityComponent
  let f₀ := extendIdentityComponentByZero f.val
  refine ⟨R.extendTestFunction hI χ f₀, R.extendTestFunction_mem_testFunction hI χ
    (Units.continuous_val.comp hχ) ?_⟩
  let := moduleNormedRing A
  let := moduleNormedAlgebra A
  let : T2Space G := R.isEmbedding.t2Space
  let := R₀.expChartedSpace
  let := S.expChartedSpace
  obtain ⟨hs, hc, _⟩ := (mem_testFunction S).mp f.property
  have hc' : HasCompactSupport f.val := hc.comp_homeomorph
    (S.fullSliceEquiv (R.zeroGroup_identityComponent_zeroReductive hI)).symm.toHomeomorph
  exact (R₀.mem_testFunction_of_fullSlice (R.zeroGroup_zeroReductive hI)
    (R.zeroReductive_lieSplitComponent hI)).mpr
    ⟨R₀.contMDiff_extendIdentityComponentByZero hs, hasCompactSupport_extendIdentityComponentByZero hc'⟩

/-- The measure on the zero group of the identity component is Haar. -/
theorem isHaarMeasure_zeroGroupIdentityComponentSlice (hI : R.IsInnerType)
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] :
    let S := (R.zeroReductive hI).identityComponent
    ((R.zeroGroupIdentityComponentMeasure μ).comap S.zeroGroup.subtype).IsHaarMeasure := by
  let S := (R.zeroReductive hI).identityComponent
  let := R.secondCountableTopology_zeroGroup
  let := R.isHaarMeasure_zeroGroupIdentityComponentMeasure hI μ
  let e := S.fullSliceEquiv (R.zeroGroup_identityComponent_zeroReductive hI)
  exact Measure.IsHaarMeasure.comap (f := S.zeroGroup.subtype) (mH := inferInstance) _
    e.toHomeomorph.isOpenEmbedding

/-- Integration of the extended test intertwines the inclusion of a closed
identity-component subrepresentation. -/
theorem integratedOperator_extendZeroGroupIdentityComponentTest
    (hI : R.IsInnerType) {δ : HilbertRepresentation.{v, w} G} {χ : R.splitComponent →* ℂˣ}
    (hχ : Continuous χ) (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
    (C : Submodule ℂ δ.Space) (hC : IsClosed (C : Set δ.Space))
    (hstab : ∀ g ∈ H, ∀ x ∈ C, (δ.restrict R.zeroGroup).action g x ∈ C)
    (f : TestFunction (R.zeroReductive hI).identityComponent 1) :
    let σ := (δ.restrict R.zeroGroup).subrepresentation H C hC hstab
    let S := (R.zeroReductive hI).identityComponent
    let ν := (R.zeroGroupIdentityComponentMeasure μ).comap S.zeroGroup.subtype
    letI := R.isHaarMeasure_zeroGroupIdentityComponentSlice hI μ
    C.subtypeL.comp (integratedOperator σ ν f) =
      (integratedOperator δ μ (R.extendZeroGroupIdentityComponentTest hI hχ f)).comp C.subtypeL := by
  let S₀ := (R.zeroReductive hI).identityComponent
  let σ := (δ.restrict R.zeroGroup).subrepresentation H C hC hstab
  let μH := R.zeroGroupIdentityComponentMeasure μ
  let ν := μH.comap S₀.zeroGroup.subtype
  let : ν.IsHaarMeasure := R.isHaarMeasure_zeroGroupIdentityComponentSlice hI μ
  let e := S₀.fullSliceEquiv (R.zeroGroup_identityComponent_zeroReductive hI)
  let := moduleNormedRing A
  let := moduleNormedAlgebra A
  let : T2Space G := R.isEmbedding.t2Space
  let := R.secondCountableTopology_zeroGroup
  let := R.locallyCompactSpace_zeroGroup
  have hH := (R.zeroReductive hI).isOpen_connectedComponentOfOne
  have hme : MeasurableEmbedding (Subtype.val : S₀.zeroGroup → H) :=
    e.toHomeomorph.isOpenEmbedding.measurableEmbedding
  have hνmap : MeasurePreserving (Subtype.val : S₀.zeroGroup → H) ν μH := by
    refine ⟨hme.measurable, ?_⟩
    change (μH.comap (Subtype.val : S₀.zeroGroup → H)).map Subtype.val = μH
    rw [hme.map_comap, Subtype.range_coe, R.zeroGroup_identityComponent_zeroReductive hI,
      Subgroup.coe_top, Measure.restrict_univ]
  change C.subtypeL.comp (integratedOperator σ ν f) = _
  ext1 x
  change ↥C at x
  let F := R.extendZeroGroupIdentityComponentTest hI hχ f
  change C.subtypeL (∫ y : S₀.zeroGroup, f.val y • σ.action (y : H) x ∂ν) =
    ∫ g : R.zeroGroup, F.val g • δ.action (g : G) (x : δ.Space) ∂μ
  let b (g : R.zeroGroup) := extendIdentityComponentByZero f.val g • δ.action (g : G) (x : δ.Space)
  calc
    _ = ∫ y : S₀.zeroGroup, f.val y • δ.action (((y : H) : R.zeroGroup) : G) (x : δ.Space) ∂ν :=
      (C.subtypeL.integral_comp_comm (integrable_testFunction_action σ ν f x)).symm
    _ = ∫ y : H, f.val y • δ.action ((y : R.zeroGroup) : G) (x : δ.Space) ∂μH :=
      hνmap.integral_comp hme (fun y : H => f.val y • δ.action ((y : R.zeroGroup) : G) (x : δ.Space))
    _ = ∫ g in (H : Set R.zeroGroup), b g ∂μ := by
      rw [← integral_subtype_comap hH.measurableSet]
      simp only [b, extendIdentityComponentByZero_coe]
      rfl
    _ = ∫ g : R.zeroGroup, b g ∂μ :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun g hg => by
        simp only [b, extendIdentityComponentByZero_of_notMem f.val hg, zero_smul]
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun g => by
      change b g = R.extendTestFunction hI χ (extendIdentityComponentByZero f.val) g •
        δ.action (g : G) (x : δ.Space)
      rw [show R.extendTestFunction hI χ (extendIdentityComponentByZero f.val) g =
        extendIdentityComponentByZero f.val g from
        congrFun (R.extendTestFunction_restrict hI χ _) g])

/-- An ambient regular character supplies trace class for the integrated test
of each closed identity-component subrepresentation. -/
theorem isTraceClass_integratedOperator_zeroGroupIdentityComponent
    (hI : R.IsInnerType) {δ : HilbertRepresentation.{v, w} G} {χ : R.splitComponent →* ℂˣ}
    (hχ : Continuous χ) (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] {Θ : R.zeroGroup → ℂ}
    (hΘ : IsRegularCharacterFunction δ χ μ Θ)
    (C : Submodule ℂ δ.Space) (hC : IsClosed (C : Set δ.Space))
    (hstab : ∀ g ∈ H, ∀ x ∈ C, (δ.restrict R.zeroGroup).action g x ∈ C)
    (f : TestFunction (R.zeroReductive hI).identityComponent 1) :
    let σ := (δ.restrict R.zeroGroup).subrepresentation H C hC hstab
    let S := (R.zeroReductive hI).identityComponent
    let ν := (R.zeroGroupIdentityComponentMeasure μ).comap S.zeroGroup.subtype
    letI := R.isHaarMeasure_zeroGroupIdentityComponentSlice hI μ
    IsTraceClass (integratedOperator σ ν f) := by
  let S₀ := (R.zeroReductive hI).identityComponent
  let σ := (δ.restrict R.zeroGroup).subrepresentation H C hC hstab
  let μH := R.zeroGroupIdentityComponentMeasure μ
  let ν := μH.comap S₀.zeroGroup.subtype
  let : ν.IsHaarMeasure := R.isHaarMeasure_zeroGroupIdentityComponentSlice hI μ
  let : CompleteSpace C := hC.completeSpace_coe
  let F := R.extendZeroGroupIdentityComponentTest hI hχ f
  have hF := ((hasTraceOn_iff_integratedOperator δ μ F _).mp (hΘ.2.2 F.val F.property)).1
  have he := R.integratedOperator_extendZeroGroupIdentityComponentTest hI hχ μ C hC hstab f
  have he' : integratedOperator σ ν f =
      C.orthogonalProjectionOnto ∘L integratedOperator δ μ F ∘L C.subtypeL := by
    ext1 x
    change ↥C at x
    have hx : C.subtypeL (integratedOperator σ ν f x) = integratedOperator δ μ F (C.subtypeL x) :=
      DFunLike.congr_fun he x
    change integratedOperator σ ν f x =
      C.orthogonalProjectionOnto (integratedOperator δ μ F (C.subtypeL x))
    rw [← hx]
    exact (C.orthogonalProjectionOnto_mem_subspace_eq_self _).symm
  change IsTraceClass (integratedOperator σ ν f)
  rw [he']
  exact isTraceClass_compression C (integratedOperator δ μ F) hF

end Langlands.RealReductive.RealReductiveGroup
