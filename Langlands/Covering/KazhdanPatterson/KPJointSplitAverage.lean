import Langlands.Covering.KazhdanPatterson.KPJointSplitTest
import Langlands.Covering.KazhdanPatterson.KPSplitPowerIntegral
import Langlands.Covering.KazhdanPatterson.KPTraceNormalizedTensor

/-! # Normalized joint tests after split-centre integration -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace Langlands.KazhdanPatterson
open BaseChange JacquetLanglands TraceFormula Global Filter KTheory KPArchRadial AdelicBlockDeterminantCharacter
open NormalizedTwoCocycle.Extension (inl)
open scoped Classical NNReal
attribute [local instance] trivialCoefficientAction
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} {C : KPTraceCoverData hζ 2 c} {he : Even n}
local notation "H" => AdelicGL.determinantNormOne K 2
local notation "L" => fun w => GeneralLinear 2 (KTheory.placeCompletion K w)
local notation "D" => C.datum
local notation "E" => (D).cocycle.Extension
local notation "M" => E ⧸ kpSplitCentreLift D
local notation "d" => kpTraceCoverSplit D C.levels C.proj (by decide : (2 : ℕ) ≠ 0)
  (fun b => Subtype.ext b.property)
open _root_.MeasureTheory
variable [MeasurableSpace ℝ≥0ˣ] (α : Measure ℝ≥0ˣ)
variable (T : ∀ v : NumberField.InfinitePlace K, MatchingOperator v C he)
  (a : (∀ v : NumberField.InfinitePlace K, GeneralLinear 2 (placeCompletion K (.inr v))) → ℂ)
  (f : ∀ v : FinitePlace K, GeneralLinear 2 (placeCompletion K (.inl v)) → ℂ)
  (u : ∀ v : FinitePlace K, (C.datum.localCocycle (.inl v)).Extension → ℂ)
local notation "hr" => (by decide : (2 : ℕ) ≠ 0)

/-- Integral of the ordinary joint source over the positive scalar section. -/
def kpJointSplitSource (x : ∀ v : NumberField.InfinitePlace K, (L) (.inr v)) : ℂ :=
  ∫ t, splitTranslate a t x ∂α

theorem kpJointLinearTest_splitSource (g : H) :
    kpJointLinearTest (kpJointSplitSource α a) f g =
      ∫ t, kpJointLinearTest (splitTranslate a t) f g ∂α := by
  simp only [kpJointLinearTest, kpJointSplitSource, integral_mul_const]

theorem kpJointCoverTest_splitSource (g : M) :
    kpJointCoverTest T (kpJointSplitSource α a) u g =
      ∫ t, kpJointCoverTest T (splitTranslate a t) u g ∂α := by
  let := C.topology
  let := C.group
  let := (D).adelicTopology
  simp only [kpJointCoverTest, kpJointFullCoverTest, kpJointSplitSource, integral_const_mul]

theorem kpJointFullLinearTest_normalized :
    kpTraceNormalizedSplit (kpTraceNormSplit hr).symm α 1 (kpJointFullLinearTest a f) =
      kpJointLinearTest (kpJointSplitSource α a) f := by
  funext g
  rw [kpJointLinearTest_splitSource, kpTraceNormalizedSplit, kpTraceSplitAverage]
  simp only [inv_one, one_mul, ContinuousMulEquiv.symm_symm, kpJointFullLinearTest_split]

variable [BorelSpace ℝ≥0ˣ] [α.IsHaarMeasure] {T f u}

theorem kpJointFiniteData.fullCoverTest_average (h : kpJointFiniteData C f u)
    (hT : ∀ v, MatchesSplitScalar (T v)) (g : M) :
    letI := C.topology
    letI := C.group
    letI := (D).adelicTopology
    kpTraceSplitAverage d α (kpJointFullCoverTest T a u) g =
      (n : ℂ) * kpJointCoverTest T (kpJointSplitSource α a) u g := by
  let := C.topology
  let := C.group
  let := (D).adelicTopology
  rw [kpTraceSplitAverage, kpSplitIntegral_eq_pow α (NeZero.pos n), kpJointCoverTest_splitSource,
    Complex.real_smul, Complex.ofReal_natCast]
  simp only [h.fullCoverTest_split a hT]

theorem kpJointFiniteData.fullCoverTest_normalized (h : kpJointFiniteData C f u)
    (hT : ∀ v, MatchesSplitScalar (T v)) :
    letI := C.topology
    letI := C.group
    letI := (D).adelicTopology
    kpTraceNormalizedSplit d α (n : ℂ) (kpJointFullCoverTest T a u) =
      kpJointCoverTest T (kpJointSplitSource α a) u := by
  let := C.topology
  let := C.group
  let := (D).adelicTopology
  funext g
  have hmul : kpTraceNormalizedSplit d α (n : ℂ) (kpJointFullCoverTest T a u) g =
      (n : ℂ)⁻¹ * kpTraceSplitAverage d α (kpJointFullCoverTest T a u) g := integral_const_mul _ _
  rw [hmul, h.fullCoverTest_average α a hT, inv_mul_cancel_left₀ (NeZero.ne (n : ℂ))]

end Langlands.KazhdanPatterson
