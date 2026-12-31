import Langlands.Covering.KazhdanPatterson.KPRankTwoJordanMellinTest
import Langlands.Covering.KazhdanPatterson.KPRankTwoJordanMellinDilation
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

/-- The contribution of the exceptional Jordan sum over a signed change of cutoff. -/
def jordanMellinIncrement (U : C_c(Y, ℂ)) (c r : ℝ) : ℂ :=
  jordanMellinRemainder C μI μK w U (r+c) - jordanMellinRemainder C μI μK w U r

/-- Every fixed shift of the exceptional Jordan sum gives an asymptotically
vanishing difference. -/
theorem tendsto_jordanMellinRemainder_add_sub (U : C_c(Y, ℂ)) (c : ℝ) :
    Tendsto (jordanMellinIncrement C μI μK w U c) atTop (𝓝 0) := by
  let T := jordanNonpowerIndices C w U
  have ht (a) (ha : a ∈ T) :
      Tendsto (fun r => jordanTwistedMellin K μI (χ a) (jordanCompactTest C μK U a) (r+c) -
        jordanTwistedMellin K μI (χ a) (jordanCompactTest C μK U a) r) atTop (𝓝 0) := by
    have hnp : ¬ ∃ x : Kˣ, x^n = a := by
      rintro ⟨x,rfl⟩
      exact (Finset.mem_filter.mp ha).2 ⟨πw (diagonalUnits K x),by rw [map_pow,map_pow]⟩
    obtain ⟨hg,hc⟩ := jordanCompactTest_continuous_compact C μK U a
    exact tendsto_jordanTwistedMellin_add_sub K μI (χ a) (continuous_jordanIdeleTwist C a)
      (norm_jordanIdeleTwist C a) (jordanIdeleTwist_rational C a) (jordanIdeleTwist_nonpower C hnp)
      (jordanIdeleTwist_split C a) hg hc c
  have he := tendsto_finsetSum T ht
  simp only [Finset.sum_const_zero,Finset.sum_sub_distrib] at he
  exact he

/-- An affine asymptotic of a multiple of the Mellin remainder has slope zero. -/
theorem jordanMellinRemainder_slope_zero (U : C_c(Y, ℂ)) {d a b : ℂ}
    (h : Tendsto (fun r : ℝ => d * jordanMellinRemainder C μI μK w U r - (r : ℂ) * a)
      atTop (𝓝 b)) : a = 0 := by
  have h₁ : Tendsto (fun r : ℝ => r+1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
  have hs := (tendsto_jordanMellinRemainder_add_sub C μI μK w U 1).const_mul d
  have ht := hs.sub ((h.comp h₁).sub h)
  rw [mul_zero,sub_self,sub_self] at ht
  have hz : Tendsto (fun _ : ℝ => a) atTop (𝓝 0) := by
    refine ht.congr' (Eventually.of_forall fun r => ?_)
    simp only [jordanMellinIncrement,Function.comp_apply,Complex.ofReal_add,Complex.ofReal_one]
    ring
  exact tendsto_nhds_unique tendsto_const_nhds hz

/-- A period asymptotic to a multiple of the exceptional sum plus a constant
converges whenever it admits an affine asymptotic. -/
theorem tendsto_of_sub_jordanMellinRemainder (U : C_c(Y, ℂ)) {P : ℝ → ℂ} {d a b e : ℂ}
    (hP : Tendsto (fun r : ℝ => P r - d * jordanMellinRemainder C μI μK w U r) atTop (𝓝 e))
    (h : Tendsto (fun r : ℝ => P r - (r : ℂ) * a) atTop (𝓝 b)) :
    a = 0 ∧ Tendsto P atTop (𝓝 b) ∧
      Tendsto (fun r => d * jordanMellinRemainder C μI μK w U r) atTop (𝓝 (b-e)) := by
  have ht : Tendsto (fun r : ℝ => d * jordanMellinRemainder C μI μK w U r - (r : ℂ) * a)
      atTop (𝓝 (b-e)) := (h.sub hP).congr' (Eventually.of_forall fun r => by ring)
  have ha := jordanMellinRemainder_slope_zero C μI μK w U ht
  exact ⟨ha,by simpa only [ha,mul_zero,sub_zero] using h,by simpa only [ha,mul_zero,sub_zero] using ht⟩

end Langlands.KazhdanPatterson.RankTwoMoments
