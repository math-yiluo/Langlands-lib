import Langlands.Covering.KazhdanPatterson.KPJointSplitPeriod
import Langlands.Covering.KazhdanPatterson.KPRankTwoJordanAdeleOrbit

/-! # The split orbital sum and its Jordan correction -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson.RankTwoMoments
open _root_.MeasureTheory _root_.MeasureTheory.Measure
open Langlands.Global Langlands.Global.GeneralLinearGroupPoints Langlands.TraceFormula
open scoped Pointwise Classical CompactlySupported
open Langlands.QuotientIntegration Langlands.Global.AdelicBlockDeterminantCharacter
open scoped NNReal _root_.Matrix
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace
variable (F : Type) [Field F] [NumberField F]
local notation "N" => AdelicGL.determinantNormOne F 2
local notation "A" => Adeles F
local notation "Z" => ordinaryDiagonal F
local notation "K" => jordanCompact F
private local instance : T2Space (N) := (normOneAdelicHomeomorph F 2).symm.toHomeomorph.isEmbedding.t2Space
private local instance : LocallyCompactSpace (Adeles F) := adeles_locallyCompactSpace F
private local instance : SecondCountableTopology (Adeles F) := adeles_secondCountableTopology F
private local instance : T2Space (Adeles F) := adeles_t2Space F
private local instance : CompactSpace (K) := isCompact_iff_compactSpace.mp (isCompact_jordanCompact F)
local notation "D" => rationalDiagonal F
local notation "S" => RegularSplitPair F
private local instance : MeasurableSpace (Adeles F) := borel _
private local instance : BorelSpace (Adeles F) := ⟨rfl⟩
variable [LocallyCompactSpace (AdelicGL.determinantNormOne F 2)]
  [SecondCountableTopology (AdelicGL.determinantNormOne F 2)]
  [MeasurableSpace (AdelicGL.determinantNormOne F 2)] [BorelSpace (AdelicGL.determinantNormOne F 2)]
  {μN : Measure (AdelicGL.determinantNormOne F 2)} [IsHaarMeasure μN]
  (m : CommonCentralizerMeasures (adelicDeterminantNormOneRational F 2) (ordinaryDiagonal F) μN)
  (μA : Measure (Adeles F)) [IsAddHaarMeasure μA]
  (μK : Measure (↥(jordanCompact F))) [IsHaarMeasure μK]
local notation "Λ" => Subgroup.subgroupOf (adelicDeterminantNormOneRational F 2) Z
local notation "π" => leftQuotientMap Λ
local notation "R" => fun u => splitPairsOver (ordinaryClasses F u)

/-- The unweighted Abel transform packaged as a compact test on the torus. -/
def splitAbelTest (u : C_c(↥N, ℂ)) : C_c(↥Z, ℂ) where
  toFun := splitAbelTransform F μA μK u (fun _ _ => 1)
  continuous_toFun := continuous_splitAbelTransform F μA μK u continuous_const
  hasCompactSupport' := hasCompactSupport_splitAbelTransform F μA μK u _

omit [LocallyCompactSpace (N)] [SecondCountableTopology (N)] [MeasurableSpace (N)] [BorelSpace (N)] in
theorem splitAbelKernel_scalar (u : C_c(↥N, ℂ)) (a : Fˣ) :
    splitAbelKernel F u (D (fun _ => a)) = ordinaryJordanAdeleTest F u a := by
  rfl

theorem splitAbelTest_scalar (u : C_c(↥N, ℂ)) (a : Fˣ) :
    splitAbelTest F μA μK u (D (fun _ => a)) =
      ∫ p, ordinaryJordanAdeleTest F u a p ∂μA.prod μK := by
  change splitAbelTransform F μA μK u (fun _ _ => 1) _ = _
  simp only [splitAbelTransform, one_mul, splitAbelKernel_scalar]

theorem splitAbelTest_regular (u : C_c(↥N, ℂ)) (s : S) (hs : s ∉ (R) u) :
    splitAbelTest F μA μK u (D s.val) = 0 := by
  change splitAbelTransform F μA μK u (fun _ _ => 1) (D s.val) = 0
  simp only [splitAbelTransform, ← splitOrbitTest_abel F s, splitOrbitTest_eq_zero F u hs,
    Pi.zero_apply, mul_zero, integral_zero]

theorem splitPeriodization_abel (u : C_c(↥N, ℂ)) :
    splitPeriodization F (splitAbelTest F μA μK u) (π 1) =
      (∑ s ∈ (R) u, splitAbelTest F μA μK u (D s.val)) +
        ∑' a : Fˣ, ∫ p, ordinaryJordanAdeleTest F u a p ∂μA.prod μK := by
  rw [splitPeriodization_one, tsum_eq_sum (s := (R) u) (fun s hs => splitAbelTest_regular F μA μK u s hs)]
  simp only [splitAbelTest_scalar]

/-- A single normalization computes every regular split sum by subtracting
its scalar Jordan integrals from the torus periodization. -/
theorem splitOrbitSum_eq_abel : ∃ c : ℝ≥0, 0 < c ∧ ∀ u : C_c(↥N, ℂ),
    (∑ s ∈ (R) u, splitOrbitIntegral F m.orbital u s) = (c : ℂ) *
      (splitPeriodization F (splitAbelTest F μA μK u) (π 1) -
        ∑' a : Fˣ, ∫ p, ordinaryJordanAdeleTest F u a p ∂μA.prod μK) := by
  obtain ⟨c,hc,he⟩ := splitOrbitIntegral_eq_abel F m μA μK
  refine ⟨c,hc,fun u => ?_⟩
  rw [splitPeriodization_abel, add_sub_cancel_right, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => he s u

end Langlands.KazhdanPatterson.RankTwoMoments
