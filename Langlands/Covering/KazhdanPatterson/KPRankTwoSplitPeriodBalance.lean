import Langlands.Covering.KazhdanPatterson.KPRankTwoSplitClassDifference
import Langlands.Covering.KazhdanPatterson.KPRankTwoSplitPowerMultiplicity

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace Langlands.KazhdanPatterson.RankTwoMoments
open _root_.MeasureTheory _root_.MeasureTheory.Measure QuotientIntegration BaseChange JacquetLanglands
open TraceFormula Global KTheory KPArchRadial
open scoped Classical NNReal
attribute [local instance] trivialCoefficientAction
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

open Langlands.GroupScheme Langlands.Global.AdelicGroupPoints
  Langlands.Global.RestrictionSplitCentre Langlands.Global.GeneralLinearGroupPoints
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 350000
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} (C : KPTraceCoverData hζ 2 0)
local notation "H" => AdelicGL.determinantNormOne K 2
local notation "Δ" => adelicDeterminantNormOneRational K 2
local notation "R" => kpTraceNormOneEmbedding K 2
local notation "X" => RationalGL K 2
local notation "D" => C.datum
local notation "M" => (D).cocycle.Extension ⧸ kpSplitCentreLift D
open scoped CompactlySupported
local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of K)
open _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj
private local instance : IsAffine (GLG).X.left := GroupScheme.GeneralLinear.isAffine_groupScheme (Fin 2) _
private local instance : Smooth (GLG).X.hom := GroupScheme.GeneralLinear.smoothStatement (Fin 2) _

private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance (i : KTheory.NumberFieldPlace K) :
    IsTopologicalGroup (C.datum.localCocycle i).Extension := C.group i
private local instance : TopologicalSpace C.datum.cocycle.Extension := C.datum.adelicTopology
private local instance : IsTopologicalGroup C.datum.cocycle.Extension :=
  C.datum.adelic_isTopologicalGroup C.levels
private local instance : T2Space (H) := (normOneAdelicHomeomorph K 2).symm.toHomeomorph.isEmbedding.t2Space
local notation "ν₀" => ordinaryPeriodMeasure K 1
private local instance : DiscreteTopology (Δ) := kpTraceNormOneRational_discrete K 2
local notation "Y" => LeftQuotient Δ
local notation "P" => RegularSplitPair K
local notation "O" => splitClassPeriod K ν₀
local notation "L" => fun u => splitPairsOver (ordinaryClasses K u)
local notation "G" => coveringClasses C
local notation "T" => fun s : P => Function.Injective (s.val ^ n)
variable (F : C_c(↥(AdelicGL.determinantNormOne K 2), ℂ))
    (U : C_c(C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum, ℂ))
    (A : Set (LeftQuotient (adelicDeterminantNormOneRational K 2)))

/-- A common finite index set for the regular split powers on both sides.
It is independent of the window. -/
def splitPeriodPairs : Finset P :=
  ((L) F).filter (T) ∪ splitPowerPairsOver n (G U)

theorem mem_splitPeriodPairs (s : P) :
    s ∈ splitPeriodPairs C F U ↔ (T) s ∧
      (splitPairClass s ∈ ordinaryClasses K F ∨ splitPowerClass n s ∈ G U) := by
  rw [splitPeriodPairs, Finset.mem_union, Finset.mem_filter, mem_splitPairsOver,
    mem_splitPowerPairsOver]
  tauto

/-- All covering classes other than regular split power classes. -/
def outsideCoverPowerPeriod : ℂ :=
  ∑ c ∈ G U with ¬IsRegularSplitPower n c, coveringClassPeriod C U A c

theorem splitClassPeriod_eq_zero {s : P} (hs : s ∉ (L) F) : O F A s = 0 := by
  have h : splitPairClass s ∉ rationalClassSupport R F := fun h => hs
    ((mem_splitPairsOver _ _).mpr ((finite_ordinaryClassSupport K F).mem_toFinset.mpr h))
  unfold splitClassPeriod
  simp only [rationalClassKernel_eq_zero Δ R F h, integral_zero]

theorem coveringClassPeriod_eq_zero {c : ConjClasses X} (hc : c ∉ G U) :
    coveringClassPeriod C U A c = 0 := by
  have h := fun h => hc ((finite_coverClassSupport C U).mem_toFinset.mpr h)
  unfold coveringClassPeriod projectedClassPeriod
  refine (integral_congr_ae ?_).trans (integral_zero _ _)
  filter_upwards with q
  unfold projectedClassKernel
  refine (tsum_congr fun x => ?_).trans tsum_zero
  exact of_not_not fun hn => h ⟨x.val,x.property,_,hn⟩

/-- Each regular split power occurs once per ordering and pair of roots. -/
theorem sum_splitClassDifference :
    (∑ s ∈ splitPeriodPairs C F U, splitClassDifference C F U A s) =
      (∑ s ∈ (L) F with (T) s, O F A s) -
      2 * (n : ℂ) ^ 2 * ∑ c ∈ G U with IsRegularSplitPower n c, coveringClassPeriod C U A c := by
  unfold splitPeriodPairs splitClassDifference
  rw [Finset.sum_sub_distrib, ← sum_splitPowerPairsOver hζ (G U) (coveringClassPeriod C U A)]
  congr 1
  · refine (Finset.sum_subset Finset.subset_union_left ?_).symm
    intro s hs hn
    have hs' := mem_splitPowerPairsOver.mp ((Finset.mem_union.mp hs).resolve_left hn)
    exact splitClassPeriod_eq_zero F A (fun h => hn (Finset.mem_filter.mpr ⟨h,hs'.1⟩))
  · refine (Finset.sum_subset Finset.subset_union_right ?_).symm
    intro s hs hn
    have hs' := Finset.mem_filter.mp ((Finset.mem_union.mp hs).resolve_right hn)
    exact coveringClassPeriod_eq_zero C U A (c := splitPowerClass n s)
      (fun h => hn (mem_splitPowerPairsOver.mpr ⟨hs'.2,h⟩))

/-- The ordinary diagonal period in the given window. -/
def ordinaryDiagonalPeriod : ℂ :=
  ∫ q in A, twistedKernelDiagonal Δ (MonoidHom.id _) (fun _ h => h) F q ∂ν₀

variable [LocallyCompactSpace (AdelicGL.determinantNormOne K 2)]
  [SecondCountableTopology (AdelicGL.determinantNormOne K 2)]
  [MeasurableSpace (AdelicGL.determinantNormOne K 2)]
  [BorelSpace (AdelicGL.determinantNormOne K 2)]
  {μN : Measure (AdelicGL.determinantNormOne K 2)} [μN.IsHaarMeasure] [μN.IsMulRightInvariant]
  (hν : IsCompatible (adelicDeterminantNormOneRational K 2) μN Measure.count (ordinaryPeriodMeasure K 1))
include hν

theorem ordinaryDiagonalPeriod_eq_split (hA : IsCompact A) :
    ordinaryDiagonalPeriod F A = outsideSplitIntegral K ν₀ F A + (∑ s ∈ (L) F, O F A s) / 2 := by
  unfold ordinaryDiagonalPeriod
  rw [integral_eq_sum_rationalClassKernel kpTraceNormOneEmbedding_injective
    kpTraceNormOneEmbedding_range hν F (finite_ordinaryClassSupport K F) hA, sum_splitPairsOver]
  rfl

/-- Exact balance for compact windows. The factor `n` on the covering side is
the regular elliptic multiplicity. The excess split multiplicity contributes
an ordinary term and a correction for pairs with singular power. -/
theorem splitPeriod_balance (hA : IsCompact A) :
    ordinaryDiagonalPeriod F A - n * C.coveringPeriod U A =
      outsideSplitIntegral K ν₀ F A - n * outsideCoverPowerPeriod C U A +
        (((n : ℂ) - 1) * (∑ s ∈ (L) F, O F A s) +
          (∑ s ∈ (L) F with ¬(T) s, O F A s) +
          (∑ s ∈ splitPeriodPairs C F U, splitClassDifference C F U A s)) / (2 * n) := by
  rw [ordinaryDiagonalPeriod_eq_split F A hν hA, coveringPeriod_eq_sum C U hA,
    sum_splitClassDifference, ← Finset.sum_filter_add_sum_filter_not (G U) (IsRegularSplitPower n)
      (coveringClassPeriod C U A), ← Finset.sum_filter_add_sum_filter_not ((L) F) (T) (O F A)]
  unfold outsideCoverPowerPeriod
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  field_simp
  ring

end Langlands.KazhdanPatterson.RankTwoMoments
