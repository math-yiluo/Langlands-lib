import Langlands.Covering.KazhdanPatterson.KPRankTwoJordanMellinRemainder
import Langlands.Covering.KazhdanPatterson.KPRankTwoJordanMellinConvergence
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
namespace Langlands.KazhdanPatterson.RankTwoMoments
open _root_.MeasureTheory _root_.MeasureTheory.Measure QuotientIntegration BaseChange JacquetLanglands
open TraceFormula Global KTheory KPArchRadial
open scoped Classical NNReal
attribute [local instance] trivialCoefficientAction
open Langlands.GroupScheme Langlands.Global.AdelicGroupPoints
  Langlands.Global.GeneralLinearStandardFamily Langlands.Global.GeneralLinearGroupPoints
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 350000
open Filter
open scoped _root_.Topology CompactlySupported
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} (C : KPTraceCoverData hζ 2 0)
local notation "H" => AdelicGL.determinantNormOne K 2
private local instance : T2Space (H) := (normOneAdelicHomeomorph K 2).symm.toHomeomorph.isEmbedding.t2Space
local notation "D" => jordanCompact K
variable
  [MeasurableSpace (AdelicGL.determinantNormOne K 2)] [BorelSpace (AdelicGL.determinantNormOne K 2)]
  [MeasurableSpace (Ideles K)] [BorelSpace (Ideles K)]
  (μI : Measure (Ideles K)) [μI.IsHaarMeasure]
  (μK : Measure (↥(jordanCompact K))) [μK.IsHaarMeasure]
private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance (i : KTheory.NumberFieldPlace K) :
    IsTopologicalGroup (C.datum.localCocycle i).Extension := C.group i
private local instance : TopologicalSpace C.datum.cocycle.Extension := C.datum.adelicTopology
private local instance : IsTopologicalGroup C.datum.cocycle.Extension :=
  C.datum.adelic_isTopologicalGroup C.levels
open Langlands.Global.NormOneIdeleClass
variable (w : InfinitePlace K)
private local instance : T2Space (Adeles K) := adeles_t2Space K
private local instance : SecondCountableTopology (Adeles K) := adeles_secondCountableTopology K
private local instance : LocallyCompactSpace (Adeles K) := adeles_locallyCompactSpace K
private local instance : CompactSpace (↥D) := isCompact_iff_compactSpace.mp (isCompact_jordanCompact K)
private local instance : T2Space (↥D) := Topology.IsEmbedding.subtypeVal.t2Space
private local instance : BorelSpace (↥D) := inferInstanceAs (BorelSpace {x : H // x ∈ D})
local notation "A" => Adeles K
local notation "Y" => C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum
local notation "χ" => jordanIdeleTwist C
local notation "U₀" => coverJordanAdeleTest C
local notation "πw" => infiniteIdeleProjection K w

omit [MeasurableSpace (Ideles K)] [BorelSpace (Ideles K)] in
/-- The compact average is a continuous compactly supported test on the adèles. -/
theorem jordanCompactTest_continuous_compact (U : C_c(Y, ℂ)) (a : Kˣ) :
    Continuous (jordanCompactTest C μK U a) ∧ HasCompactSupport (jordanCompactTest C μK U a) := by
  obtain ⟨hf,hc⟩ := coverJordanAdeleTest_continuous_compact C U a
  constructor
  · obtain ⟨M,hM⟩ := (hc.isCompact_range hf).bddAbove_image continuous_norm.continuousOn
    unfold jordanCompactTest
    refine continuous_of_dominated (bound := fun _ => M) (fun y => ?_) (fun y => ?_)
      (integrable_const M) ?_
    · exact (hf.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · exact Eventually.of_forall fun k => hM (Set.mem_image_of_mem _ (Set.mem_range_self _))
    · exact Eventually.of_forall fun k => hf.comp (continuous_id.prodMk continuous_const)
  · apply HasCompactSupport.of_support_subset_isCompact (hc.image continuous_fst)
    intro y hy
    by_contra hn
    have hz (k : ↥D) : U₀ U a (y,k) = 0 := by
      by_contra h
      exact hn ⟨(y,k),subset_tsupport _ h,rfl⟩
    exact hy (by simp [jordanCompactTest,hz])

/-- The sum of limiting Mellin values at the exceptional scalars. -/
def jordanMellinConstant (U : C_c(Y, ℂ)) : ℂ :=
  ∑ a ∈ jordanNonpowerIndices C w U, jordanMellinValue K μI (χ a) (jordanCompactTest C μK U a)

omit [BorelSpace ↥H] [BorelSpace (Ideles K)]
  [μI.IsHaarMeasure] [μK.IsHaarMeasure] in
theorem jordanMellinConstant_zero (h : n ≠ 2 ∨ ¬ w.IsReal) (U : C_c(Y, ℂ)) :
    jordanMellinConstant C μI μK w U = 0 := by
  rw [jordanMellinConstant,jordanNonpowerIndices_empty C w h U,Finset.sum_empty]

/-- The exceptional sum converges if the compact averages have a translation bound. -/
theorem tendsto_jordanMellinRemainder_of_average (U : C_c(Y, ℂ))
    (h : ∀ a ∈ jordanNonpowerIndices C w U, JordanTranslationBound K (jordanCompactTest C μK U a)) :
    Tendsto (jordanMellinRemainder C μI μK w U) atTop (𝓝 (jordanMellinConstant C μI μK w U)) := by
  unfold jordanMellinRemainder jordanMellinConstant
  apply tendsto_finsetSum
  intro a ha
  have hnp : ¬ ∃ x : Kˣ, x^n = a := by
    rintro ⟨x,rfl⟩
    exact (Finset.mem_filter.mp ha).2 ⟨πw (diagonalUnits K x),by rw [map_pow,map_pow]⟩
  obtain ⟨hg,hc⟩ := jordanCompactTest_continuous_compact C μK U a
  exact tendsto_jordanTwistedMellin K μI (χ a) (continuous_jordanIdeleTwist C a)
    (norm_jordanIdeleTwist C a) (jordanIdeleTwist_rational C a) (jordanIdeleTwist_nonpower C hnp)
    (jordanIdeleTwist_split C a) hg hc (h a ha)

/-- A translation bound before averaging suffices when it is uniform in the compact variable. -/
theorem tendsto_jordanMellinRemainder (U : C_c(Y, ℂ))
    (h : ∀ a ∈ jordanNonpowerIndices C w U, ∃ L : ℝ, 0 ≤ L ∧
      ∀ᶠ b : A in 𝓝 0, ∀ R : ℝ, 0 ≤ R → (∀ v : InfinitePlace K, ‖b.1 v‖ ≤ R) →
        ∀ y : A, ∀ k : ↥D, ‖U₀ U a (y - b,k) - U₀ U a (y,k)‖ ≤ L * R) :
    Tendsto (jordanMellinRemainder C μI μK w U) atTop (𝓝 (jordanMellinConstant C μI μK w U)) := by
  apply tendsto_jordanMellinRemainder_of_average
  intro a ha
  exact jordanTranslationBound_integral K μK (coverJordanAdeleTest_continuous_compact C U a).1 (h a ha)

end Langlands.KazhdanPatterson.RankTwoMoments
