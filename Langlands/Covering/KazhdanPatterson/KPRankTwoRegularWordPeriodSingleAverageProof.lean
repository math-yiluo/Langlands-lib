import Langlands.Covering.KazhdanPatterson.KPRankTwoRegularWordPeriodSingleAverageStatement
import Langlands.Covering.KazhdanPatterson.KPRankTwoRegularWordOrbitProof
import Langlands.Covering.KazhdanPatterson.KPRankTwoRegularSupportProof
import Langlands.Covering.KazhdanPatterson.KPRankTwoRegularPeriodProof
import Langlands.Covering.KazhdanPatterson.KPOrdinaryWordConvolutionProof
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6900000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 350000
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory _root_.MeasureTheory.Measure QuotientIntegration BaseChange JacquetLanglands
open TraceFormula Global KTheory KPArchRadial RankTwoMoments Filter
open Langlands.GroupScheme Langlands.Global.AdelicGroupPoints
  Langlands.Global.GeneralLinearStandardFamily Langlands.Global.GeneralLinearGroupPoints
  Langlands.Global.ArthurParabolicSpaces Langlands.Global.ArthurTruncation
  Langlands.Global.AdelicSiegelFactors Langlands.GroupScheme.RealTorusSpace
  Langlands.Global.RestrictionSplitCentre
open Langlands.GroupScheme.GeneralLinear (diagonalMatrixUnits)
open _root_.AlgebraicGeometry
open scoped Classical _root_.Topology CompactlySupported CategoryTheory.MonObj
attribute [local instance] trivialCoefficientAction
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace
attribute [local irreducible] family

open GlobalClassFieldTheory.Reciprocity IsDedekindDomain HarmonicAnalysis KPTraceCoverData
open NumberField hiding FinitePlace InfinitePlace
open NormalizedTwoCocycle.Extension (inl)
open Langlands.Global.ArchimedeanGL
open scoped NNReal
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
  LocalFieldTopology.generalLinear_t2Space LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace
private local instance : MeasurableSpace ℝ≥0ˣ := borel _
private local instance : BorelSpace ℝ≥0ˣ := ⟨rfl⟩

private theorem stabilize_period {Idx : Type*} {p : Filter Idx} [p.NeBot]
    {φ : ℝ → ℂ} {v : Idx → ℂ} (M : ℂ)
    (h : ∀ᶠ s in p, Tendsto φ atTop (𝓝 (v s))) :
    ∃ B, (∀ᶠ s in p, B = M * v s) ∧ Tendsto (fun r => M * φ r) atTop (𝓝 B) := by
  obtain ⟨s, hs⟩ := h.exists
  refine ⟨M * v s, ?_, hs.const_mul M⟩
  exact h.mono fun t ht => congrArg (M * ·) (tendsto_nhds_unique hs ht)

private theorem descend_test {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [Group X] [Group Y] (e : X ≃ₜ* Y) (f : Y → ℂ)
    (hc : Continuous (f ∘ e)) (hk : HasCompactSupport (f ∘ e)) :
    Continuous f ∧ HasCompactSupport f := by
  have he : (f ∘ e) ∘ e.symm = f := funext fun x => congrArg f (e.apply_symm_apply x)
  refine ⟨he ▸ hc.comp e.symm.continuous, ?_⟩
  rw [← he]
  exact hk.comp_homeomorph e.symm.toHomeomorph

/-- Truncated geometric comparison for the normalized kernels obtained by
inserting a common mixed word at the tame places. -/
theorem kpRankTwoRegularWordPeriodSingleAverage : KPRankTwoRegularWordPeriodSingleAverageStatement := by
  intro K _ _ _ n _ hζ C G₀ H Δ _ _ _ _ _ _ _ P hK hρ hmax μN _ _ m y hν Γ hr d α _ V hv
    τ Fv f u hm t b k hk hc hg he hb g hgb W G S tG tg t₂ ms bs μw hμw ϖ j U hU T L J f₀ z l
    w k' f' u' a A M
  let := C.topology
  have := C.group
  let := C.datum.adelicTopology
  have := C.datum.adelic_isTopologicalGroup C.levels
  have ht := (kpOrdinaryWordConvolution K V g f).2 l
  have ho := descend_test (adelicHomeomorph K 2) (kpJointFullLinearTest
    (g.val.val ∘ (jointCoordinates K).symm) f') ht.1 ht.2.1
  rw [hgb] at ho
  have hF := kpTraceNormalizedSplit_test (kpTraceNormSplit hr).symm α 1 ho.1 ho.2
  let F : C_c(↥H, ℂ) := ⟨⟨_, hF.1⟩, hF.2⟩
  have hFe : ⇑F = kpJointLinearTest A f' := kpJointFullLinearTest_normalized α a f'
  have h' := kpLabelConvolutionWord K n hζ C V hv u (fun v a x => by
    simpa only [Units.val_inv_eq_inv_val] using (hm v).1 a x) b k hk hc hg he μw U hU T w
  obtain ⟨hsc, hlc⟩ := kpSplitCentreQuotient_countable_lc C.datum C.levels C.proj
  let := kpSplitCentreQuotient_t2Space C.datum C.levels C.proj hr (fun x => Subtype.ext x.property)
  have hU' := kpTraceNormalizedSplit_test d α (n : ℂ) (k := k') h'.1 h'.2.1
  let U' : C_c(C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum, ℂ) := ⟨⟨_, hU'.1⟩, hU'.2⟩
  have hbal : KPRegularOrbitBalance C A f' u' F U' :=
    kpRankTwoRegularWordOrbit K n hζ C α V hv (fun v => f v) u hm b k hk hc hg he μw w
  have hs := kpRankTwoRegularSupport K n hζ C α b k' f' hb h'.2.2.1 (fun x y hxy =>
    fun hz => hxy ((h'.2.2.2.1 x y).trans (by rw [hz, zero_mul]))) F U' rfl rfl
  have hp := kpRankTwoRegularPeriod K n hζ C P hK hρ hmax μN m y hν A f' u' F U'
    hbal hs.1 hs.2.1 hs.2.2
  obtain ⟨B,hB,htend⟩ := stabilize_period M hp
  refine ⟨F, U', B, hFe, rfl, hbal, hB, ?_⟩
  have hper (r : ℝ) : ordinaryJointPeriod α V J a f₀ z r l = M * ordinaryDiagonalPeriod F (J r) := by
    unfold ordinaryDiagonalPeriod
    rw [hFe]
    rfl
  refine htend.congr' (Eventually.of_forall fun r => ?_)
  dsimp only
  erw [hper]
  rw [mul_sub, mul_sub, ← mul_assoc M (n : ℂ), mul_left_comm M (r : ℂ)]

end Langlands.KazhdanPatterson
