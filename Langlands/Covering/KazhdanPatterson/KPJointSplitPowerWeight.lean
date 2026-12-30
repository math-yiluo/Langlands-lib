import Langlands.Covering.KazhdanPatterson.KPRankTwoSplitBalanceAffine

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

variable [LocallyCompactSpace (AdelicGL.determinantNormOne K 2)]
  [SecondCountableTopology (AdelicGL.determinantNormOne K 2)]
variable [MeasurableSpace (AdelicGL.determinantNormOne K 2)]
  [BorelSpace (AdelicGL.determinantNormOne K 2)]
  {μN : Measure (AdelicGL.determinantNormOne K 2)}
  (m : CommonCentralizerMeasures (adelicDeterminantNormOneRational K 2) (ordinaryDiagonal K) μN)
local notation "E" => fun S : Finset (FinitePlace K) =>

  ∀ s : P₀, OrbitEvaluationData S (δ s.val) (splitDiagonalMeasures K m s).orbital
variable (b : AdelicGroupPoints K (GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of K)))
local notation "G" => weightedSplitOrbitIntegral K hK hρ b m.orbital
local notation "p₀" => kpSplitCentreQuotientProjection C.datum (Nat.succ_ne_zero 1)
local notation "q₀" => QuotientGroup.mk' (kpSplitCentreLift C.datum)
local notation "τ" => (q₀).comp C.rationalLift

variable (C U) in
/-- The ordinary test for the power contribution at a specified ordered root.
An ordered pair with coincident powers contributes zero here. -/
def splitPowerTest (s : P₀) : C_c(↥H, ℂ) :=
  if h : Function.Injective (s.val ^ n) then
    powerOrbitExtension C (δ s.val) ((regular_splitPower_iff n s).mpr h) U
  else 0

omit [MeasurableSpace ℝ≥0ˣ] [BorelSpace ℝ≥0ˣ] [MeasurableSpace (AdelicGL.determinantNormOne K 2)]
  [BorelSpace (AdelicGL.determinantNormOne K 2)] in
theorem splitPowerTest_mk (s : P₀) (h : Function.Injective (s.val ^ n))
    (g : C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum) :
    splitOrbitTest K s.val (splitPowerTest C U s) (leftQuotientMap (ordinaryDiagonal K) (p₀ g)) =
      U (g⁻¹ * τ (δ s.val ^ n) * g) := by
  rw [splitPowerTest,dite_eq_left h,splitOrbitTest_mk]
  exact powerOrbitExtension_mk C (δ s.val) _ U g

omit [MeasurableSpace ℝ≥0ˣ] [BorelSpace ℝ≥0ˣ] [MeasurableSpace (AdelicGL.determinantNormOne K 2)]
  [BorelSpace (AdelicGL.determinantNormOne K 2)] in
theorem splitPowerTest_support (s : P₀) (hs : s ∉ splitPowerPairsOver n (coveringClasses C U)) :
    splitOrbitTest K s.val (splitPowerTest C U s) = 0 := by
  funext z
  obtain ⟨g,rfl⟩ := show ∃ g, leftQuotientMap (ordinaryDiagonal K) g = z from Quotient.exists_rep z
  by_cases h : Function.Injective (s.val ^ n)
  · obtain ⟨x,rfl⟩ := (kpSplitCentreQuotientProjection_isOpenQuotientMap C.datum C.levels C.proj
      (Nat.succ_ne_zero 1)).surjective g
    rw [splitPowerTest_mk s h]
    by_contra hx
    exact hs (mem_splitPowerPairsOver.mpr ⟨h,(finite_coverClassSupport C U).mem_toFinset.mpr
      ⟨δ s.val ^ n,rfl,x,hx⟩⟩)
  · rw [splitPowerTest,dite_eq_right h,splitOrbitTest_mk]
    rfl

private theorem splitPowerWeight_at (h : kpJointSplitPair α T a f u F U)
    (hT : ∀ v, MatchesSplitScalar (T v)) (s : D₀) :
    ∀ᶠ S : Finset (FinitePlace K) in atTop, ∀ e : (E) S,
      (∑ i : I ⊕ S, splitOrbitProduct α T a f u (δ s.val.val)
        ((regular_splitPower_iff n s.val).mpr ((mem_splitPeriodPairs C F U s.val).mp s.property).1)
        (e s.val) (fun w => localOrbitWeight K hK hρ hmax b w s.val) i) =
        G F s.val - G (splitPowerTest C U s.val) s.val := by
  have hi := ((mem_splitPeriodPairs C F U s.val).mp s.property).1
  have hx := (regular_splitPower_iff n s.val).mpr hi
  let B := powerOrbitExtension C (δ s.val.val) hx U
  let := m.rightInvariant
  let := m.finiteOnCompacts
  let := m.orbital_compatible.regular
  obtain ⟨S₁,h₁⟩ := weightedSplitOrbitIntegral_joint K hK hρ hmax b m.orbital F
  obtain ⟨S₂,h₂⟩ := weightedSplitOrbitIntegral_joint K hK hρ hmax b m.orbital B
  obtain ⟨S₃,h₃⟩ := orbitWeightDifference_eq_splitOrbitProduct α hK hρ hmax h hT s.val hx
  filter_upwards [eventually_finset_atTop_subset S₁, eventually_finset_atTop_subset S₂,
    eventually_finset_atTop_subset S₃] with S hS₁ hS₂ hS₃
  intro e
  rw [splitPowerTest, dite_eq_left hi, h₁ S hS₁, h₂ S hS₂, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← splitDiagonalMeasures_integral_weight K m hK hρ hmax s.val F b (kpJointPlaces S i),
    ← splitDiagonalMeasures_integral_weight K m hK hρ hmax s.val B b (kpJointPlaces S i)]
  unfold B
  rw [powerOrbitExtension_spec]
  exact (h₃ S hS₃ (e s.val) b i).symm

/-- The global weighted difference after restoring the ordinary multiplicity.
Both series have finite support, with no dependence on local evaluation data. -/
theorem splitPowerWeight_eq (h : kpJointSplitPair α T a f u F U)
    (hT : ∀ v, MatchesSplitScalar (T v)) :
    ∀ᶠ S : Finset (FinitePlace K) in atTop, ∀ e : (E) S,
      splitExcess n L (fun s => ∑ i : I ⊕ S, W b m.orbital F (kpJointPlaces S i).swap s) +
        splitLocalDifferences α hK hρ hmax T a f u F U m b e =
        (n : ℂ) * (∑' s, G F s) - ∑' s, G (splitPowerTest C U s) s := by
  let := m.rightInvariant
  let := m.finiteOnCompacts
  let := m.orbital_compatible.regular
  obtain ⟨S₀,h₀⟩ := weightedSplitOrbitIntegral_joint K hK hρ hmax b m.orbital F
  filter_upwards [eventually_finset_atTop_subset S₀, eventually_all.mpr
    (splitPowerWeight_at α hK hρ hmax m b h hT)] with S hS hD
  intro e
  have ha (s : P₀) (hs : s ∉ L) := (splitOrbitIntegral_support K hK hρ b m.orbital F s hs).2
  have hb (s : P₀) (hs : s ∉ D₀) : G (splitPowerTest C U s) s = 0 := by
    have hn : s ∉ splitPowerPairsOver n (coveringClasses C U) :=
      fun h' => hs (Finset.mem_union_right _ h')
    simp [weightedSplitOrbitIntegral, splitPowerTest_support s hn]
  have he : (∑ s ∈ D₀, G F s) = ∑ s ∈ L with Function.Injective (s.val ^ n), G F s := by
    refine (Finset.sum_subset Finset.subset_union_left ?_).symm
    intro s hs hn
    exact ha s fun hl => hn (Finset.mem_filter.mpr ⟨hl,((mem_splitPeriodPairs C F U s).mp hs).1⟩)
  have ht : splitLocalDifferences α hK hρ hmax T a f u F U m b e =
      ∑ s ∈ D₀, (G F s - G (splitPowerTest C U s) s) := by
    rw [← Finset.sum_coe_sort, splitLocalDifferences]
    exact Finset.sum_congr rfl fun s _ => hD s e
  rw [ht,Finset.sum_sub_distrib, he, tsum_eq_sum ha, tsum_eq_sum hb,
    ← funext (h₀ S hS), splitExcess]
  have hc := Finset.sum_filter_add_sum_filter_not L (fun s => Function.Injective (s.val ^ n)) (G F)
  linear_combination hc

end Langlands.KazhdanPatterson.RankTwoMoments
