import Langlands.Representation.RealReductive.FullSliceSmoothCharacter
import Langlands.Representation.RealReductive.LocalTensoringTrace

noncomputable section

open Function Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.Archimedean
  MeasureTheory Set TopologicalSpace
open scoped ContDiff Manifold

set_option autoImplicit false

namespace Langlands.RealReductive

open private eqOn_of_test_integrals_eq from
  Langlands.Representation.Archimedean.HarishChandraRegularEigenfunction

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w i

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}

local notation "I" => 𝓘(ℝ, R.lieAlgebra)
local notation "Test" => ManifoldTestFunction I G

private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup I ∞ G := R.lieGroup ∞
private local instance : LieGroup I (minSmoothness ℝ 3) G := R.lieGroup _

/-- A continuous regular density for the trace on tests supported sufficiently
near each regular point of the group. -/
def IsLocalRegularTraceDensity (π : HilbertRepresentation.{v, w} G)
    (χ : R.splitComponent →* ℂˣ) [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    (μ : Measure R.zeroGroup) (Θ : G → ℂ) : Prop :=
  ContinuousOn Θ R.regularSet ∧
    ∀ x ∈ R.regularSet, ∃ U : Opens G, x ∈ U ∧ (U : Set G) ⊆ R.regularSet ∧
      ∀ f : TestFunction R χ, tsupport f.val ⊆ U →
        Integrable (fun g : R.zeroGroup => f.val g * Θ g) μ ∧
          HasTraceOn π.action R.zeroGroup μ f.val (∫ g : R.zeroGroup, f.val g * Θ g ∂μ)

variable [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
  {μ : Measure R.zeroGroup} {χ : R.splitComponent →* ℂˣ}

namespace RealReductiveGroup

variable (R)

set_option backward.isDefEq.respectTransparency false in
/-- On a full slice, tests supported in an open set distinguish continuous densities there. -/
theorem eqOn_of_fullSlice_test_integrals [μ.IsHaarMeasure] (h₀ : R.zeroGroup = ⊤)
    (hs : R.lieSplitComponent = ⊥) {V : Set G} (hV : IsOpen V) {a b : G → ℂ}
    (ha : ContinuousOn a V) (hb : ContinuousOn b V)
    (h : ∀ f : TestFunction R χ, tsupport f.val ⊆ V →
      Integrable (fun g : R.zeroGroup => f.val g * a g) μ ∧
        Integrable (fun g : R.zeroGroup => f.val g * b g) μ ∧
        (∫ g : R.zeroGroup, f.val g * a g ∂μ) = ∫ g : R.zeroGroup, f.val g * b g ∂μ) :
    EqOn a b V := by
  let := R.t2Space
  let := R.secondCountableTopology
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let e := R.fullSliceEquiv h₀
  let ν := μ.map e
  let : ν.IsHaarMeasure := e.isHaarMeasure_map μ
  refine eqOn_of_test_integrals_eq (E := R.lieAlgebra) ν hV ha hb ?_
  intro f hf
  let t := R.fullSliceTestOfManifoldTest (χ := χ) h₀ hs f
  obtain ⟨hia, hib, he⟩ := h t hf
  let emb := e.toHomeomorph.measurableEmbedding
  exact ⟨emb.integrable_map_iff.mpr hia, emb.integrable_map_iff.mpr hib,
    (emb.integral_map (fun g : G => f.val g * a g)).trans
      (he.trans (emb.integral_map (fun g : G => f.val g * b g)).symm)⟩

/-- Local continuous trace densities on a full slice agree on overlaps and glue to
a continuous regular trace density. -/
theorem exists_isLocalRegularTraceDensity [μ.IsHaarMeasure] (h₀ : R.zeroGroup = ⊤)
    (hs : R.lieSplitComponent = ⊥) {π : HilbertRepresentation.{v, w} G}
    (U : R.regularSet → Opens G) (hxU : ∀ x : R.regularSet, (x : G) ∈ U x)
    (hU : ∀ x, (U x : Set G) ⊆ R.regularSet)
    (a : R.regularSet → G → ℂ) (ha : ∀ x, ContinuousOn (a x) (U x))
    (htrace : ∀ x (f : TestFunction R χ), tsupport f.val ⊆ U x →
      Integrable (fun g : R.zeroGroup => f.val g * a x g) μ ∧
        HasTraceOn π.action R.zeroGroup μ f.val (∫ g : R.zeroGroup, f.val g * a x g ∂μ)) :
    ∃ Θ : G → ℂ, IsLocalRegularTraceDensity (R := R) π χ μ Θ ∧
      ∀ x, EqOn Θ (a x) (U x) := by
  classical
  have hoverlap (x y : R.regularSet) : EqOn (a x) (a y) ((U x : Set G) ∩ U y) := by
    refine R.eqOn_of_fullSlice_test_integrals (μ := μ) (χ := χ)
      h₀ hs ((U x).isOpen.inter (U y).isOpen)
      ((ha x).mono inter_subset_left) ((ha y).mono inter_subset_right) ?_
    intro f hf
    obtain ⟨hix, htx⟩ := htrace x f (hf.trans inter_subset_left)
    obtain ⟨hiy, hty⟩ := htrace y f (hf.trans inter_subset_right)
    have hex := ((hasTraceOn_iff_integratedOperator π μ f _).mp htx).2
    have hey := ((hasTraceOn_iff_integratedOperator π μ f _).mp hty).2
    exact ⟨hix, hiy, hex.symm.trans hey⟩
  let Θ (g : G) : ℂ := if h : g ∈ R.regularSet then a ⟨g, h⟩ g else 0
  have hΘ (x : R.regularSet) : EqOn Θ (a x) (U x) := by
    intro g hg
    have hgreg := hU x hg
    rw [show Θ g = a ⟨g, hgreg⟩ g by simp [Θ, hgreg]]
    exact hoverlap ⟨g, hgreg⟩ x ⟨hxU ⟨g, hgreg⟩, hg⟩
  have hcont : ContinuousOn Θ R.regularSet := by
    intro x hx
    let y : R.regularSet := ⟨x, hx⟩
    exact (((ha y).congr (hΘ y)).continuousAt ((U y).isOpen.mem_nhds (hxU y))).continuousWithinAt
  refine ⟨Θ, ⟨hcont, fun x hx => ?_⟩, hΘ⟩
  let y : R.regularSet := ⟨x, hx⟩
  refine ⟨U y, hxU y, hU y, fun f hf => ?_⟩
  have he : (fun g : R.zeroGroup => f.val g * Θ g) = fun g : R.zeroGroup => f.val g * a y g := by
    funext g
    by_cases hg : (g : G) ∈ U y
    · rw [hΘ y hg]
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hg (hf h)), zero_mul, zero_mul]
  rw [he]
  exact htrace y f hf

end RealReductiveGroup

namespace TensoringCharacterProjector

set_option backward.isDefEq.respectTransparency false in
/-- The local trace of a tensoring image is obtained by right central differentiation
of a tensor character germ, using only local traces of the seed. -/
theorem exists_isLocalRegularTraceDensity_of_localCharacter
    [μ.IsHaarMeasure] {δ π F : HilbertRepresentation.{v, w} G} [FiniteDimensional ℂ F.Space]
    {ρδ : Representation ℂ R.maximalCompact (harishChandraSpace R δ.toFrechet)}
    {dδ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R δ.toFrechet)}
    {ζ : R.envelopingCenter →ₐ[ℂ] ℂ} {J : Type i} {ψ : J → R.envelopingCenter →ₐ[ℂ] ℂ}
    (p : TensoringCharacterProjector (R := R) (π := π) (F := F) ρδ dδ ζ ψ)
    (hR : R.IsInnerType) (h₀ : R.zeroGroup = ⊤) (hs : R.lieSplitComponent = ⊥)
    (hδ : IsHarishChandraModuleOf R δ.toFrechet ρδ dδ) {θ : R.zeroGroup → ℂ}
    (hθ : ∀ x ∈ R.regularSet, ∃ U : Opens G, x ∈ U ∧
      ∀ f : TestFunction R χ, tsupport f.val ⊆ U →
        Integrable (fun g : R.zeroGroup => f.val g * θ g) μ ∧
          HasTraceOn π.action R.zeroGroup μ f.val (∫ g : R.zeroGroup, f.val g * θ g ∂μ))
    (hGerm : ∀ x ∈ R.regularSet, ∃ U : Opens G, x ∈ U ∧ (U : Set G) ⊆ R.regularSet ∧ ∃ q : Test,
      ∀ g : R.zeroGroup, (g : G) ∈ U →
        q.val g = θ g * Matrix.trace (F.finiteDimensionalMatrix g))
    (hTrace : ∀ f : TestFunction R χ, IsTraceClass (integratedOperator δ μ f)) :
    ∃ Θ : G → ℂ, IsLocalRegularTraceDensity (R := R) δ χ μ Θ ∧
      ∀ x ∈ R.regularSet, ∃ U : Opens G, x ∈ U ∧ (U : Set G) ⊆ R.regularSet ∧ ∃ q : Test,
        (∀ g : R.zeroGroup, (g : G) ∈ U →
          q.val g = θ g * Matrix.trace (F.finiteDimensionalMatrix g)) ∧
        EqOn Θ (R.fullSliceRightEnvelopingTest (χ := χ) h₀ hs p.centerElement q).val U := by
  let := R.t2Space
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  choose V hxV hθV using fun x : R.regularSet => hθ x x.property
  choose U hxU hU q hq using fun x : R.regularSet => hGerm x x.property
  let W (x : R.regularSet) := U x ⊓ V x
  let a (x : R.regularSet) := R.fullSliceRightEnvelopingTest (χ := χ) h₀ hs p.centerElement (q x)
  have ha (x : R.regularSet) : Continuous (a x).val :=
    ((R.mem_testFunction_of_fullSlice h₀ hs).mp (a x).property).1.continuous
  have htrace (x : R.regularSet) (f : TestFunction R χ) (hf : tsupport f.val ⊆ W x) :
      Integrable (fun g : R.zeroGroup => f.val g * (a x).val g) μ ∧
        HasTraceOn δ.action R.zeroGroup μ f.val
          (∫ g : R.zeroGroup, f.val g * (a x).val g ∂μ) := by
    have hfcont := ((R.mem_testFunction_of_fullSlice h₀ hs).mp f.property).1.continuous
    have hfcomp := ((mem_testFunction R).mp f.property).2.1
    refine ⟨((hfcont.comp continuous_subtype_val).mul
      ((ha x).comp continuous_subtype_val)).integrable_of_hasCompactSupport hfcomp.mul_right, ?_⟩
    let b := R.fullSliceEnvelopingTest h₀ hs p.centerElement.val f
    have hb : tsupport b.val ⊆ V x :=
      (tsupport_leftRegularTestEnvelopingAction_subset I _ (R.fullSliceManifoldTest h₀ hs f)).trans
        (hf.trans inter_subset_right)
    have hTensor := R.hasTraceOn_tensorFiniteDimensional_of_tsupport_subset F h₀ hs
      (hθV x) b hb
    have hT := (hasTraceOn_iff_integratedOperator (F.tensorFiniteDimensional π) μ b _).mp hTensor.2
    have he := p.operatorTrace_eq_of_traceClass hR h₀ hs hδ f (hTrace f) hT.1
    apply (hasTraceOn_iff_integratedOperator δ μ f _).mpr
    refine ⟨hTrace f, he.trans (hT.2.trans ?_)⟩
    exact R.integral_fullSliceEnvelopingTest_mul_of_eqOn μ hR h₀ hs p.centerElement
      f (q x) (hq x) (hf.trans inter_subset_left)
  obtain ⟨Θ, hΘ, hΘa⟩ := R.exists_isLocalRegularTraceDensity (μ := μ) (χ := χ) h₀ hs W
    (fun x => ⟨hxU x, hxV x⟩) (fun x => inter_subset_left.trans (hU x))
    (fun x => (a x).val) (fun x => (ha x).continuousOn) htrace
  refine ⟨Θ, hΘ, fun x hx => ?_⟩
  let y : R.regularSet := ⟨x, hx⟩
  exact ⟨W y, ⟨hxU y, hxV y⟩, inter_subset_left.trans (hU y), q y,
    fun g hg => hq y g hg.1, hΘa y⟩

set_option backward.isDefEq.respectTransparency false in
/-- A tensoring image with trace-class integrated actions has a regular local trace
density given by right central differentiation of the tensor character. -/
theorem exists_isLocalRegularTraceDensity
    [μ.IsHaarMeasure] {δ π F : HilbertRepresentation.{v, w} G} [FiniteDimensional ℂ F.Space]
    {ρδ : Representation ℂ R.maximalCompact (harishChandraSpace R δ.toFrechet)}
    {dδ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R δ.toFrechet)}
    {ζ : R.envelopingCenter →ₐ[ℂ] ℂ} {J : Type i} {ψ : J → R.envelopingCenter →ₐ[ℂ] ℂ}
    (p : TensoringCharacterProjector (R := R) (π := π) (F := F) ρδ dδ ζ ψ)
    (hR : R.IsInnerType) (h₀ : R.zeroGroup = ⊤) (hs : R.lieSplitComponent = ⊥)
    (hδ : IsHarishChandraModuleOf R δ.toFrechet ρδ dδ)
    (hirr : π.IsIrreducible) (hunit : π.IsUnitary)
    {θ : R.zeroGroup → ℂ} (hθ : IsRegularCharacterFunction π χ μ θ)
    (hTrace : ∀ f : TestFunction R χ, IsTraceClass (integratedOperator δ μ f)) :
    ∃ Θ : G → ℂ, IsLocalRegularTraceDensity (R := R) δ χ μ Θ ∧
      ∀ x ∈ R.regularSet, ∃ U : Opens G, x ∈ U ∧ (U : Set G) ⊆ R.regularSet ∧ ∃ q : Test,
        (∀ g : R.zeroGroup, (g : G) ∈ U →
          q.val g = θ g * Matrix.trace (F.finiteDimensionalMatrix g)) ∧
        EqOn Θ (R.fullSliceRightEnvelopingTest (χ := χ) h₀ hs p.centerElement q).val U := by
  exact p.exists_isLocalRegularTraceDensity_of_localCharacter hR h₀ hs hδ
    (fun x _ => ⟨⊤, Set.mem_univ x, fun f _ => ⟨hθ.2.1 f.val f.property, hθ.2.2 f.val f.property⟩⟩)
    (fun _ hx => R.exists_fullSliceTensorCharacterGerm hR h₀ hs hirr hunit hθ F hx) hTrace

end TensoringCharacterProjector

end Langlands.RealReductive
