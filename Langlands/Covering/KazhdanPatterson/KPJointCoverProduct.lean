import Langlands.Covering.KazhdanPatterson.KPJointCoverOperator
import Langlands.Covering.KazhdanPatterson.KPJointProductOperator
import Langlands.Covering.KazhdanPatterson.KPGenuineArchKernel

/-! # The two factors of the covering action -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3800000
set_option maxRecDepth 8192
namespace Langlands.KazhdanPatterson.KPTraceCoverData
open _root_.MeasureTheory MeasureTheory.Measure Global HarmonicAnalysis KTheory KPArchRadial
open BaseChange JacquetLanglands TraceFormula Langlands.Covering.CentralCover
open Langlands.Covering.GenuineAutomorphic
open scoped NNReal Classical
attribute [local instance] trivialCoefficientAction

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
    {hζ : (primitiveRoots n K).Nonempty} (C : KPTraceCoverData hζ 2 0) {he : Even n}

local notation "D" => C.datum
local notation "E" => (D).cocycle.Extension
local notation "M" => E ⧸ kpSplitCentreLift D
local notation "cov" => isFiniteCentralCovering_kpCoverProjection D C.levels C.proj
local notation "hr" => (by decide : (2 : ℕ) ≠ 0)
local notation "d" => kpTraceCoverSplit D C.levels C.proj hr (fun b => Subtype.ext b.property)
local notation "hσ" => WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ 0 C.hc C.ρ C.hJ
  C.s C.hs C.hcoeff C.hTor

private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance (i : KTheory.NumberFieldPlace K) :
    IsTopologicalGroup (C.datum.localCocycle i).Extension := C.group i
private local instance : TopologicalSpace C.datum.cocycle.Extension := C.datum.adelicTopology
private local instance : IsTopologicalGroup C.datum.cocycle.Extension :=
  C.datum.adelic_isTopologicalGroup C.levels
private local instance : T2Space E := (cov).t2Space
private local instance : T2Space M := kpSplitCentreQuotient_t2Space D C.levels C.proj hr
  (fun b => Subtype.ext b.property)
private local instance : SecondCountableTopology M := (kpSplitCentreQuotient_countable_lc D C.levels C.proj).1
private local instance : LocallyCompactSpace M := (kpSplitCentreQuotient_countable_lc D C.levels C.proj).2
private local instance : MeasurableSpace ℝ≥0ˣ := borel _
private local instance : BorelSpace ℝ≥0ˣ := ⟨rfl⟩
private local instance : SecondCountableTopology ℝ≥0ˣ := Units.isEmbedding_val₀.secondCountableTopology

variable {δ : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
    (hδ : IsKPQuotientRightInvariant C.datum C.rationalLift δ) [IsFiniteMeasure δ]
    [MeasurableSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
    [BorelSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
    (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure]
    (μ : Measure (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)) [μ.IsHaarMeasure]
    {T : ∀ v : NumberField.InfinitePlace K, MatchingOperator v C he}
    {a : (∀ v : NumberField.InfinitePlace K, GeneralLinear 2 (placeCompletion K (.inr v))) → ℂ}
    {f : ∀ v : FinitePlace K, GeneralLinear 2 (placeCompletion K (.inl v)) → ℂ}
    {u : ∀ v : FinitePlace K, (C.datum.localCocycle (.inl v)).Extension → ℂ}
    (hk : Continuous (kpJointFullCoverTest T a u)) (hK : HasCompactSupport (kpJointFullCoverTest T a u))
local notation "H" => Lp ℂ 2 δ
local notation "R" => kpSplitCentreQuotientAction D δ hδ
open Langlands.GroupScheme _root_.AlgebraicGeometry
private local instance : LocallyOfFiniteType (kpLinearScheme K 2).X.hom :=
  have := (isConnectedReductive_generalLinear K (Fin 2)).smooth
  inferInstance
private local instance : MeasurableSpace E := borel _
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : LocallyCompactSpace E := (cov).locallyCompactSpace
private local instance : SecondCountableTopology E := (cov).secondCountableTopology
private local instance : (coverHaarMeasure cov).IsHaarMeasure := isHaarMeasure_coverHaarMeasure cov

open Langlands.Analysis
local notation "A" => kpPureArchimedeanSubgroup D
local notation "B" => kpFiniteAdelicCover D
local notation "q" => coverAssembly D C.levels C.proj
local notation "η" => coverHaarMeasure cov
local notation "b" => finiteCoverTensor D C.ε.val⁻¹ u

private local instance : SecondCountableTopology A := Topology.IsEmbedding.subtypeVal.secondCountableTopology
private local instance : SecondCountableTopology B := Topology.IsEmbedding.subtypeVal.secondCountableTopology
private local instance : LocallyCompactSpace A :=
  (isFiniteCentralCover_kpPureArchimedeanProjection D C.levels C.proj).locallyCompactSpace
private local instance : LocallyCompactSpace B := (finiteProjection_cover D C.levels C.proj).locallyCompactSpace

variable [MeasurableSpace (kpPureArchimedeanSubgroup C.datum)]
    [BorelSpace (kpPureArchimedeanSubgroup C.datum)]
    [MeasurableSpace (kpFiniteAdelicCover C.datum)] [BorelSpace (kpFiniteAdelicCover C.datum)]
    (β : Measure (kpPureArchimedeanSubgroup C.datum)) [β.IsHaarMeasure]
    (ν : Measure (kpFiniteAdelicCover C.datum)) [ν.IsHaarMeasure]

/-- The finite adelic action on the whole automorphic space of the cover. -/
def finiteCoverAction (g : B → ℂ) (hg : Integrable g ν) : H →L[ℂ] H :=
  integratedIsometricAction ν ((kpL2BoundedAction hδ).comp (B).subtype)
    (fun y x => (kpL2RightTranslate δ hδ y.val).norm_map x)
    (fun x => ((continuous_kpL2RightAction_orbit hδ hσ C.levels C.proj hr
      (fun z => Subtype.ext z.property) x).comp continuous_subtype_val).aestronglyMeasurable) g hg

/-- Split normalization at degree `n`, compared to the two subgroup Haar measures. -/
def jointCoverScale : ℂ := (q).splitScale d α n μ β ν η

theorem jointCoverScale_ne_zero : C.jointCoverScale α μ β ν ≠ 0 :=
  (q).splitScale_ne_zero d α n μ β ν η (Nat.cast_ne_zero.mpr (NeZero.ne n))

/-- The archimedean kernel is followed by a single finite adelic action. -/
theorem jointCoverOperator.product (h : kpJointFiniteData C f u)
    (ha : Integrable (jointTransfer T a) β) (hb : Integrable b ν) :
    C.jointCoverOperator hδ α μ hk hK = C.jointCoverScale α μ β ν •
      (C.finiteCoverAction hδ ν b hb * C.genuineArchKernel hδ β (jointTransfer T a) ha) := by
  unfold jointCoverOperator
  rw [(h.cover_factors T a).split_operator d α n μ β ν η R _ _ hk hK ha hb]
  ext1 x
  rw [_root_.smul_apply, _root_.smul_apply, mul_apply_eq_comp,
    integratedIsometricAction_apply, integratedIsometricAction_apply]
  simp only [MonoidHom.comp_apply, coverAssembly_finite, coverAssembly_arch,
    ProductAssembly.splitAction, MonoidHom.coe_mk, OneHom.coe_mk, kpTraceCoverSplit_apply]
  rfl

end Langlands.KazhdanPatterson.KPTraceCoverData
