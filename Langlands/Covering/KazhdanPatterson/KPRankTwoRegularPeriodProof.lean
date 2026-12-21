import Langlands.Covering.KazhdanPatterson.KPRankTwoRegularPeriodStatement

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
  {hζ : (primitiveRoots n K).Nonempty} {C : KPTraceCoverData hζ 2 0}
local notation "I" => NumberField.InfinitePlace K
local notation "H" => AdelicGL.determinantNormOne K 2
local notation "Δ" => adelicDeterminantNormOneRational K 2
local notation "R" => kpTraceNormOneEmbedding K 2
local notation "X" => RationalGL K 2
local notation "D" => C.datum
local notation "M" => (D).cocycle.Extension ⧸ kpSplitCentreLift D
local notation "Z" => twistedCentralizer (MonoidHom.id _)
local notation "Q" => fun x : X => LeftQuotient (Z (R x))
local notation "δ" => diagonalMatrixUnits (n := Fin 2) K

open Filter
open scoped CompactlySupported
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
variable {a : (∀ v : NumberField.InfinitePlace K, GeneralLinear 2 (KTheory.placeCompletion K (.inr v))) → ℂ}
    {f : ∀ v : FinitePlace K, GeneralLinear 2 (KTheory.placeCompletion K (.inl v)) → ℂ}
    {u : ∀ v : FinitePlace K, (C.datum.localCocycle (.inl v)).Extension → ℂ}
    {F : C_c(↥(AdelicGL.determinantNormOne K 2), ℂ)}
    {U : C_c(C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum, ℂ)}
variable [LocallyCompactSpace (AdelicGL.determinantNormOne K 2)]
  [SecondCountableTopology (AdelicGL.determinantNormOne K 2)]
variable [MeasurableSpace (AdelicGL.determinantNormOne K 2)]
  [BorelSpace (AdelicGL.determinantNormOne K 2)]
  {μN : Measure (AdelicGL.determinantNormOne K 2)} [μN.IsHaarMeasure] [μN.IsMulRightInvariant]
  (m : CommonCentralizerMeasures (adelicDeterminantNormOneRational K 2) (ordinaryDiagonal K) μN)
local notation "η₀" => fun s => (splitDiagonalMeasures K m s).orbital
open scoped _root_.Topology
variable [T2Space (AdelicGL K 2)] [LocallyCompactSpace (AdelicGL K 2)]
  [SecondCountableTopology (AdelicGL K 2)]
private local instance : DiscreteTopology (Δ) := kpTraceNormOneRational_discrete K 2
variable (b : AdelicGroupPoints K (GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of K)))
  (hν : IsCompatible (adelicDeterminantNormOneRational K 2) μN Measure.count (ordinaryPeriodMeasure K 1))
  (h : KPRegularOrbitBalance C a f u F U)
include hν

include h in
private theorem elliptic_limit {ι₀ : Type*} {l : Filter ι₀} [l.IsCountablyGenerated]
    {B : ι₀ → Set (LeftQuotient Δ)} (hc : ∀ i, IsCompact (B i)) (he : ∀ q, ∀ᶠ i in l, q ∈ B i) :
    Tendsto (fun i => ellipticPeriodBalance C F U (B i)) l (𝓝 0) := by
  have ht (d : ConjClasses X) (hd : d ∈ ellipticPeriodRoots C F U) :
      Tendsto (fun i => rationalClassPeriod Δ R ν₀ F (B i) d -
        coveringClassPeriod C U (B i) (kpTraceClassPower n d)) l (𝓝 0) := by
    have hp : IsRegularEllipticPower n (kpTraceClassPower n d) := (Finset.mem_union.mp hd).elim
      (fun hd' => (Finset.mem_filter.mp hd').2) (fun hd' => ((mem_ellipticRootsOver hζ).mp hd').1)
    obtain ⟨x,rfl⟩ := ConjClasses.exists_rep d
    have hx := (isRegularEllipticPower_iff x).mp hp
    have hxe := kpTrace_elliptic_of_power x hx
    obtain ⟨m₀⟩ := kpTrace_linear_measures μN x hxe.1
    obtain ⟨_,_,S,hS⟩ := h x hx.1
    obtain ⟨e⟩ := nonempty_orbitEvaluationData S hxe.1 m₀
    let E := powerOrbitExtension C x hx.1 U
    have heq : m₀.term F = m₀.term E := by
      unfold TwistedGeometricMeasures.term twistedOrbitalIntegral E
      rw [powerOrbitExtension_spec]
      exact congrArg (_ * ·) (hS S (by rfl) e).1
    have hlim (g : C_c(↥H, ℂ)) := tendsto_rationalClassPeriod kpTraceNormOneEmbedding_injective
      kpTraceNormOneEmbedding_range hν hc he g x (adelicRegularCentralizerCompactQuotient K 2 x hxe.2 hxe.1)
      (isClosed_normOneRationalConjugacyOrbit K 2 (by decide) x hxe.1 (R x) rfl) m₀
    have hsub := (hlim F).sub (hlim E)
    rw [heq, sub_self] at hsub
    refine hsub.congr' (Eventually.of_forall fun i => ?_)
    exact congrArg (rationalClassPeriod Δ R ν₀ F (B i) (ConjClasses.mk x) - ·)
      (coveringClassPeriod_eq_ordinary C x hx.1 U (B i)).symm
  have hl := tendsto_finsetSum (ellipticPeriodRoots C F U) ht
  rw [Finset.sum_const_zero] at hl
  exact hl

local notation "c₀" => (splitDegreeFactor K m.rational : ℂ)
local notation "w₀" => linearOrbitWeight K hK hρ hmax b
include h in
private theorem split_difference (s : RegularSplitPair K) (hx : IsRegularSemisimple (δ s.val ^ n)) :
    ∀ᶠ S : Finset (FinitePlace K) in atTop, ∀ᶠ r : ℝ in atTop,
      splitClassDifference C F U (J b r) s = -c₀ * ∑ v : S,
        orbitWeightDifference C (δ s.val) hx ((η₀) s) F U (w₀ (.inl v.val) s) := by
  let E := powerOrbitExtension C (δ s.val) hx U
  obtain ⟨S₁,h₁⟩ := splitClassPeriod_affine K hK hρ hmax m hν b F
  obtain ⟨S₂,h₂⟩ := splitClassPeriod_affine K hK hρ hmax m hν b E
  obtain ⟨_,_,S₃,h₃⟩ := h (δ s.val) hx
  filter_upwards [eventually_finset_atTop_subset S₁, eventually_finset_atTop_subset S₂,
    eventually_finset_atTop_subset S₃] with S hs₁ hs₂ hs₃
  obtain ⟨e⟩ := nonempty_orbitEvaluationData S (kpRegular_of_regular_pow hx) (splitDiagonalMeasures K m s)
  have hpair := h₃ S hs₃ e
  have h0 : splitOrbitIntegral K m.orbital F s = splitOrbitIntegral K m.orbital E s := by
    rw [← splitDiagonalMeasures_integral K m s F, ← splitDiagonalMeasures_integral K m s E]
    unfold E
    rw [powerOrbitExtension_spec]
    exact hpair.1
  let diff := fun v : KTheory.NumberFieldPlace K => orbitWeightDifference C (δ s.val) hx ((η₀) s) F U (w₀ v s)
  have hw (i : I ⊕ S) : W b m.orbital F (kpJointPlaces S i).swap s -
      W b m.orbital E (kpJointPlaces S i).swap s = diff (kpJointPlaces S i) := by
    rw [← splitDiagonalMeasures_integral_weight K m hK hρ hmax s F b (kpJointPlaces S i),
      ← splitDiagonalMeasures_integral_weight K m hK hρ hmax s E b (kpJointPlaces S i)]
    unfold E
    rw [powerOrbitExtension_spec]
    rfl
  have hw₀ : (∑ i : I ⊕ S, diff (kpJointPlaces S i)) = ∑ v : S, diff (.inl v.val) := by
    rw [Fintype.sum_sum_type]
    have hz : (∑ v : I, diff (kpJointPlaces S (.inl v))) = 0 := by
      exact Finset.sum_eq_zero fun v _ => hpair.2.1 v _ _ (linearOrbitWeight_normSplit K hK hρ hmax b (.inr v) s)
    rw [hz,zero_add]
    rfl
  have hsum := (Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hw i)).trans hw₀
  rw [Finset.sum_sub_distrib] at hsum
  filter_upwards [h₁ S hs₁ s, h₂ S hs₂ s] with r hF hE
  have hc : coveringClassPeriod C U (J b r) (ConjClasses.mk (δ s.val ^ n)) =
      splitClassPeriod K ν₀ E (J b r) s := coveringClassPeriod_eq_ordinary C (δ s.val) hx U _
  change splitClassDifference C F U (J b r) s = -c₀ * ∑ v : S, diff (.inl v.val)
  unfold splitClassDifference
  rw [hc, hF, hE, h0, ← hsum]
  ring

local notation "L₀" => splitPairsOver (ordinaryClasses K F)
local notation "D₀" => splitPeriodPairs C F U
local notation "p₀" => ∑ s ∈ L₀, splitOrbitIntegral K m.orbital F s
local notation "O" => splitClassPeriod K ν₀ F
open private regular_period_pair from Langlands.Covering.KazhdanPatterson.KPRankTwoSplitBalanceAffine

include h in
private theorem period_limit
    (ho : ∀ d ∈ ordinaryClasses K F, IsRegularClass (kpTraceClassPower n d))
    (hu : ∀ d ∈ coveringClasses C U, IsRegularClass d)
    (hg : kpTraceAntiGenuine ((QuotientGroup.mk' (kpSplitCentreLift C.datum)).comp
      (NormalizedTwoCocycle.Extension.inl C.datum.cocycle)) C.ε U) :
    ∀ᶠ S : Finset (FinitePlace K) in atTop,
      let q := ∑ s ∈ L₀, ∑ i : I ⊕ S, W b m.orbital F (kpJointPlaces S i).swap s
      let t := ∑ s : D₀, ∑ v : S, orbitWeightDifference C (δ s.val.val) (regular_period_pair s)
        ((η₀) s.val) F U (w₀ (.inl v.val) s.val)
      Tendsto (fun r : ℝ => ordinaryDiagonalPeriod F (J b r) - n * C.coveringPeriod U (J b r) -
        (r : ℂ) * (c₀ / (2 * n) * (2 * ((n : ℂ) - 1) * p₀))) atTop
        (𝓝 (-(c₀ / (2 * n)) * (((n : ℂ) - 1) * q + t))) := by
  have hO (r : ℝ) : ordinaryRemainderPeriod F (J b r) n = 0 := by
    apply Finset.sum_eq_zero
    intro d hd
    obtain ⟨hd,hd'⟩ := Finset.mem_filter.mp hd
    exact (((ordinaryRemainder_iff d).mp hd').2 (ho d hd)).elim
  have hU : ∀ᶠ r : ℝ in atTop, coverRemainderPeriod C U (J b r) = 0 := by
    filter_upwards [eventually_coverRemainderPeriod_eq_singular hK hρ b hν hg] with r hr
    rw [hr]
    apply Finset.sum_eq_zero
    intro d hd
    obtain ⟨hd,hd'⟩ := Finset.mem_filter.mp hd
    exact (hd' (hu d hd)).elim
  have hsing (r : ℝ) : (∑ s ∈ L₀ with ¬ Function.Injective (s.val ^ n), O (J b r) s) = 0 := by
    refine Finset.sum_eq_zero fun s hs => ?_
    obtain ⟨hs,hs'⟩ := Finset.mem_filter.mp hs
    have he := ho (splitPairClass s) ((mem_splitPairsOver _ s).mp hs)
    exact (hs' ((regular_splitPower_iff n s).mp ((isRegularClass_mk (δ s.val ^ n)).mp he))).elim
  have hel := elliptic_limit hν h (isCompact_splitQuotientCutoff K hK hρ b)
    (eventually_mem_splitQuotientCutoff K hK hρ b)
  have hs : ∀ᶠ S : Finset (FinitePlace K) in atTop, ∀ s : D₀, ∀ᶠ r : ℝ in atTop,
      splitClassDifference C F U (J b r) s.val = -c₀ * ∑ v : S,
        orbitWeightDifference C (δ s.val.val) (regular_period_pair s) ((η₀) s.val) F U
          (w₀ (.inl v.val) s.val) := by
    exact eventually_all.mpr fun s => split_difference hK hρ hmax m b hν h s.val (regular_period_pair s)
  obtain ⟨S₀,h₀⟩ := splitClassPeriod_affine K hK hρ hmax m hν b F
  filter_upwards [eventually_finset_atTop_subset S₀, hs] with S hS hd
  let q := ∑ s ∈ L₀, ∑ i : I ⊕ S, W b m.orbital F (kpJointPlaces S i).swap s
  let t := ∑ s : D₀, ∑ v : S, orbitWeightDifference C (δ s.val.val) (regular_period_pair s)
    ((η₀) s.val) F U (w₀ (.inl v.val) s.val)
  have hv := hel.add_const (-(c₀ / (2 * n)) * (((n : ℂ) - 1) * q + t))
  rw [zero_add] at hv
  refine hv.congr' ?_
  filter_upwards [hU, (eventually_all_finset L₀).mpr (fun s _ => h₀ S hS s), eventually_all.mpr hd]
    with r hu' hr hd'
  have hlin : (∑ s ∈ L₀, O (J b r) s) = c₀ * (2 * (r : ℂ) * p₀ - q) := by
    rw [Finset.sum_congr rfl hr, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hdiff : (∑ s ∈ D₀, splitClassDifference C F U (J b r) s) = -c₀ * t := by
    dsimp only [t]
    rw [← Finset.sum_coe_sort, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => hd' s
  rw [splitPeriod_balance C F U _ hν (isCompact_splitQuotientCutoff K hK hρ b r),
    outsideSplit_balance, hO, hu', hlin, hsing, hdiff]
  ring

end Langlands.KazhdanPatterson.RankTwoMoments

namespace Langlands.KazhdanPatterson
open RankTwoMoments

/-- The affine geometric comparison on regular power support, with finite
weighted differences for paired split classes. -/
theorem kpRankTwoRegularPeriod : KPRankTwoRegularPeriodStatement := by
  intro K _ _ n _ hζ C G H Δ _ _ _ _ _ _ _ P hK hρ hmax μN _ _ m b hν A f u F U h ho hu hg
  exact period_limit hK hρ hmax m b hν h ho hu hg

end Langlands.KazhdanPatterson
