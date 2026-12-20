import Langlands.Covering.KazhdanPatterson.KPRankTwoSplitPeriodBalance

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
  Langlands.Global.GeneralLinearStandardFamily Langlands.Global.GeneralLinearGroupPoints
  Langlands.Global.ArthurParabolicSpaces Langlands.Global.ArthurTruncation
  Langlands.Global.AdelicSiegelFactors Langlands.GroupScheme.RealTorusSpace
  Langlands.Global.RestrictionSplitCentre
open Langlands.GroupScheme.GeneralLinear (diagonalMatrixUnits)
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 350000
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {C : KPTraceCoverData hζ 2 0} {he : Even n}
local notation "I" => NumberField.InfinitePlace K
local notation "H" => AdelicGL.determinantNormOne K 2
local notation "Δ" => adelicDeterminantNormOneRational K 2
local notation "δ" => diagonalMatrixUnits (n := Fin 2) K

open Filter
open scoped CompactlySupported
variable [MeasurableSpace ℝ≥0ˣ] (α : Measure ℝ≥0ˣ)
variable [BorelSpace ℝ≥0ˣ] [IsLocallyFiniteMeasure α]
attribute [local irreducible] family
local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of K)
open _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj
private local instance : IsAffine (GLG).X.left := GroupScheme.GeneralLinear.isAffine_groupScheme (Fin 2) _
private local instance : Smooth (GLG).X.hom := GroupScheme.GeneralLinear.smoothStatement (Fin 2) _
variable {P : Subgroup (AdelicGroupPoints K (GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of K)))}
  (hK : IsIwasawaCompact (Standard.parabolicHom (family K 2).i (family K 2).ν ∅) P)
  (hρ : Function.Bijective (restrictToTorus K (family K 2).i (family K 2).ν ∅))
  (hmax : IsMaximalCompactSubgroup K (GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of K)) P)

private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance (i : KTheory.NumberFieldPlace K) :
    IsTopologicalGroup (C.datum.localCocycle i).Extension := C.group i
private local instance : TopologicalSpace C.datum.cocycle.Extension := C.datum.adelicTopology
private local instance : IsTopologicalGroup C.datum.cocycle.Extension :=
  C.datum.adelic_isTopologicalGroup C.levels
private local instance : T2Space (H) := (normOneAdelicHomeomorph K 2).symm.toHomeomorph.isEmbedding.t2Space
local notation "ν₀" => ordinaryPeriodMeasure K 1
local notation "W" => placeSplitOrbitIntegral K hK hρ hmax
local notation "J" => splitQuotientCutoff K hK hρ
variable {T : ∀ v : NumberField.InfinitePlace K, MatchingOperator v C he}
    {a : (∀ v : NumberField.InfinitePlace K, GeneralLinear 2 (KTheory.placeCompletion K (.inr v))) → ℂ}
    {f : ∀ v : FinitePlace K, GeneralLinear 2 (KTheory.placeCompletion K (.inl v)) → ℂ}
    {u : ∀ v : FinitePlace K, (C.datum.localCocycle (.inl v)).Extension → ℂ}
    {F : C_c(↥(AdelicGL.determinantNormOne K 2), ℂ)}
    {U : C_c(C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum, ℂ)}
local notation "P₀" => RegularSplitPair K
local notation "L" => splitPairsOver (ordinaryClasses K F)
local notation "D₀" => splitPeriodPairs C F U

/-- The contribution of the ordinary multiplicities remaining after comparing
one period for each ordered pair with regular power. -/
def splitExcess (n : ℕ) (A : Finset P₀) (g : P₀ → ℂ) : ℂ :=
  ((n : ℂ) - 1) * (∑ s ∈ A, g s) + ∑ s ∈ A with ¬Function.Injective (s.val ^ n), g s

omit [MeasurableSpace ℝ≥0ˣ] [BorelSpace ℝ≥0ˣ] [NumberField K] in
private theorem splitExcess_affine (n : ℕ) (A : Finset P₀) (g p q : P₀ → ℂ) (c r : ℂ)
    (h : ∀ s ∈ A, g s = c * (r * p s - q s)) :
    splitExcess n A g = c * (r * splitExcess n A p - splitExcess n A q) := by
  have he (B : Finset P₀) (hb : B ⊆ A) :
      (∑ s ∈ B, g s) = c * (r * (∑ s ∈ B, p s) - ∑ s ∈ B, q s) := by
    rw [Finset.sum_congr (s₁ := B) rfl (fun s hs => h s (hb hs)), ← Finset.mul_sum,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
  unfold splitExcess
  rw [he A (by rfl), he _ (Finset.filter_subset _ _)]
  ring

omit [MeasurableSpace ℝ≥0ˣ] [BorelSpace ℝ≥0ˣ] in
private theorem regular_period_pair (s : D₀) : IsRegularSemisimple (δ s.val.val ^ n) :=
  (regular_splitPower_iff n s.val).mpr ((mem_splitPeriodPairs C F U s.val).mp s.property).1

variable [LocallyCompactSpace (AdelicGL.determinantNormOne K 2)]
  [SecondCountableTopology (AdelicGL.determinantNormOne K 2)]
variable [MeasurableSpace (AdelicGL.determinantNormOne K 2)]
  [BorelSpace (AdelicGL.determinantNormOne K 2)]
  {μN : Measure (AdelicGL.determinantNormOne K 2)} [μN.IsHaarMeasure] [μN.IsMulRightInvariant]
  (m : CommonCentralizerMeasures (adelicDeterminantNormOneRational K 2) (ordinaryDiagonal K) μN)
local notation "η₀" => fun s => (splitDiagonalMeasures K m s).orbital
local notation "O" => splitClassPeriod K ν₀ F
local notation "c₀" => (splitDegreeFactor K m.rational : ℂ)
local notation "E" => fun S : Finset (FinitePlace K) =>
  ∀ s : P₀, OrbitEvaluationData S (δ s.val) ((η₀) s)

omit [MeasurableSpace ℝ≥0ˣ] [BorelSpace ℝ≥0ˣ] in
/-- Evaluation data can be fixed for all regular split pairs, independently of
the tests and of the truncation parameter. -/
theorem nonempty_splitPairOrbitData [T2Space (AdelicGL K 2)] [LocallyCompactSpace (AdelicGL K 2)]
    [SecondCountableTopology (AdelicGL K 2)] (S : Finset (FinitePlace K)) : Nonempty ((E) S) := by
  refine ⟨fun s => Classical.choice (nonempty_orbitEvaluationData S ?_ (splitDiagonalMeasures K m s))⟩
  simpa only [pow_one] using (regular_splitPower_iff 1 s).mpr (by simpa only [pow_one] using s.property)

variable (b : AdelicGroupPoints K (GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of K)))

variable (T a f u F U) in
/-- The part of the constant term given by differences at individual places,
before multiplication by the split degree and the multiplicity factor. -/
def splitLocalDifferences {S : Finset (FinitePlace K)} (e : (E) S) : ℂ :=
  ∑ s : D₀, ∑ i : I ⊕ S, splitOrbitProduct α T a f u (δ s.val.val) (regular_period_pair s)
    (e s.val) (fun w => localOrbitWeight K hK hρ hmax b w s.val) i

variable (hν : IsCompatible (adelicDeterminantNormOneRational K 2) μN Measure.count (ordinaryPeriodMeasure K 1))
include hν

/-- The same finite selection works for the whole regular difference sum. -/
theorem splitLocalDifferences_eventually (h : kpJointSplitPair α T a f u F U)
    (hT : ∀ v, MatchesSplitScalar (T v)) :
    ∀ᶠ S : Finset (FinitePlace K) in atTop, ∀ e : (E) S, ∀ᶠ r : ℝ in atTop,
      (∑ s ∈ D₀, splitClassDifference C F U (J b r) s) =
        -c₀ * splitLocalDifferences α hK hρ hmax T a f u F U m b e := by
  have hs : ∀ᶠ S : Finset (FinitePlace K) in atTop, ∀ s : D₀, ∀ e : (E) S, ∀ᶠ r : ℝ in atTop,
      splitClassDifference C F U (J b r) s.val = -c₀ *
        ∑ i : I ⊕ S, splitOrbitProduct α T a f u (δ s.val.val) (regular_period_pair s)
          (e s.val) (fun w => localOrbitWeight K hK hρ hmax b w s.val) i := by
    refine eventually_all.mpr fun s => ?_
    obtain ⟨S₀,h₀⟩ := splitClassPeriod_difference α hK hρ hmax m hν b h hT s.val (regular_period_pair s)
    filter_upwards [eventually_finset_atTop_subset S₀] with S hS
    exact fun e => h₀ S hS (e s.val)
  filter_upwards [hs] with S hS
  intro e
  filter_upwards [eventually_all.mpr (fun s => hS s e)] with r hr
  unfold splitLocalDifferences
  rw [← Finset.sum_coe_sort, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => hr s

/-- After removing the two outside terms, the difference of the ordinary
period and `n` times the covering period is eventually affine. -/
theorem splitPeriod_balance_affine (h : kpJointSplitPair α T a f u F U)
    (hT : ∀ v, MatchesSplitScalar (T v)) :
    ∀ᶠ S : Finset (FinitePlace K) in atTop, ∀ e : (E) S, ∀ᶠ r : ℝ in atTop,
      ordinaryDiagonalPeriod F (J b r) - n * C.coveringPeriod U (J b r) =
        outsideSplitIntegral K ν₀ F (J b r) - n * outsideCoverPowerPeriod C U (J b r) +
        c₀ / (2 * n) * (2 * (r : ℂ) * splitExcess n L (splitOrbitIntegral K m.orbital F) -
          (splitExcess n L (fun s => ∑ i : I ⊕ S, W b m.orbital F (kpJointPlaces S i).swap s) +
            splitLocalDifferences α hK hρ hmax T a f u F U m b e)) := by
  obtain ⟨S₀,h₀⟩ := splitClassPeriod_affine K hK hρ hmax m hν b F
  filter_upwards [eventually_finset_atTop_subset S₀,
    splitLocalDifferences_eventually α hK hρ hmax m b hν h hT] with S hS hd
  intro e
  filter_upwards [(eventually_all_finset L).mpr (fun s _ => h₀ S hS s), hd e] with r hr hd'
  have ho := splitExcess_affine n L (O (J b r)) (splitOrbitIntegral K m.orbital F)
    (fun s => ∑ i : I ⊕ S, W b m.orbital F (kpJointPlaces S i).swap s) c₀ (2 * (r : ℂ)) hr
  rw [splitPeriod_balance C F U _ hν (isCompact_splitQuotientCutoff K hK hρ b r), hd']
  unfold splitExcess at ho ⊢
  rw [ho]
  ring

end Langlands.KazhdanPatterson.RankTwoMoments
