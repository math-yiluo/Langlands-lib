import Langlands.Covering.KazhdanPatterson.KPRankTwoPlaceWeight
import Langlands.Covering.KazhdanPatterson.KPRankTwoRegularSplitKernel
noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Set Filter
open scoped CategoryTheory.MonObj NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 350000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Global.GeneralLinearStandardFamily Langlands.Global.GeneralLinearGroupPoints
  Langlands.Global.ArthurParabolicSpaces Langlands.Global.ArthurTruncation
  Langlands.Global.AdelicSiegelFactors Langlands.GroupScheme.RealTorusSpace
  Langlands.Global.RestrictionSplitCentre Langlands.TraceFormula Langlands.QuotientIntegration
  JacquetLanglands
open scoped CompactlySupported
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace
variable (F : Type) [Field F] [NumberField F]
local notation "𝕜" => CommRingCat.of F
local notation "G" => GroupScheme.GeneralLinear.groupScheme (Fin 2) 𝕜
local notation "H" => AdelicGroupPoints F G
local notation "𝓕" => family F 2
private local instance : IsAffine (G).X.left := GroupScheme.GeneralLinear.isAffine_groupScheme (Fin 2) _
private local instance : Smooth (G).X.hom := GroupScheme.GeneralLinear.smoothStatement (Fin 2) _
local notation "N" => AdelicGL.determinantNormOne F 2
local notation "Δ" => adelicDeterminantNormOneRational F 2
local notation "Z" => ordinaryDiagonal F
local notation "Λ" => Subgroup.subgroupOf Δ Z
local notation "π₀" => leftQuotientMap Z
private local instance : T2Space (N) :=
  (normOneAdelicHomeomorph F 2).symm.toHomeomorph.isEmbedding.t2Space
local notation "P" => RegularSplitPair F
local notation "S" => ordinaryClasses F

attribute [local irreducible] family
variable {K : Subgroup (AdelicGroupPoints F (GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of F)))}
  (hK : IsIwasawaCompact (Standard.parabolicHom (family F 2).i (family F 2).ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F (family F 2).i (family F 2).ν ∅))
local notation "C" => splitQuotientCutoff F hK hρ
local notation "I₀" => splitOrbitIntegral F
local notation "I₁" => weightedSplitOrbitIntegral F hK hρ
open NumberField
variable (hmax : IsMaximalCompactSubgroup F (GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of F)) K)
local notation "W" => placeSplitOrbitWeight F hK hρ hmax

/-- A global orbital integral with only the contribution at `v` in its weight. -/
def placeSplitOrbitIntegral (b : H) (νZ : Measure (LeftQuotient Z)) (u : C_c(↥N, ℂ))
    (v : Place F) (s : P) : ℂ :=
  ∫ q, (W b v q : ℂ) * splitOrbitTest F s.val u q ∂νZ

local notation "Iᵥ" => placeSplitOrbitIntegral F hK hρ hmax

theorem placeSplitOrbitIntegral_support (b : H) (νZ : Measure (LeftQuotient Z))
    (u : C_c(↥N, ℂ)) (v : Place F) (s : P) (hs : s ∉ splitPairsOver (S u)) :
    Iᵥ b νZ u v s = 0 := by
  simp [placeSplitOrbitIntegral, splitOrbitTest_eq_zero F u hs]

/-- One finite set of places works for every ordered regular pair for this test. -/
theorem exists_placeSplitOrbitWeight_support (b : H) (u : C_c(↥N, ℂ)) :
    ∃ V : Finset (Place F), ∀ v ∉ V, ∀ (s : P) (q : LeftQuotient Z),
      splitOrbitTest F s.val u q ≠ 0 → W b v q = 0 := by
  have he : ∀ᶠ v : Place F in cofinite, ∀ s ∈ splitPairsOver (S u), ∀ q,
      splitOrbitTest F s.val u q ≠ 0 → W b v q = 0 := by
    refine (eventually_all_finset _).mpr fun s _ => ?_
    obtain ⟨A,hA,hf⟩ := compact_splitOrbitTest F s.val s.property u
    filter_upwards [eventually_placeSplitWeight_eq_zero F hK hρ hmax
      (hA.image (continuous_translatedBase F b))] with v hv q hq
    obtain ⟨g,hg,rfl⟩ := hf hq
    exact hv _ ⟨g,hg,rfl⟩
  let hfin := eventually_cofinite.mp he
  refine ⟨hfin.toFinset, ?_⟩
  intro v hv s q hq
  have hs : s ∈ splitPairsOver (S u) := by
    by_contra h
    exact hq (by rw [splitOrbitTest_eq_zero F u h]; rfl)
  by_contra hn
  exact hv (hfin.mem_toFinset.mpr fun h => hn (h s hs q hq))

private theorem sum_placeSplitOrbitIntegral (b : H) (νZ : Measure (LeftQuotient Z))
    [IsFiniteMeasureOnCompacts νZ] (u : C_c(↥N, ℂ)) (s : P) (V : Finset (Place F))
    (hV : ∀ v ∉ V, ∀ q, splitOrbitTest F s.val u q ≠ 0 → W b v q = 0) :
    I₁ b νZ u s = ∑ v ∈ V, Iᵥ b νZ u v s := by
  let : T1Space (N) := T2Space.t1Space
  let : T2Space (LeftQuotient Z) := leftQuotient_t2Space _
    (isClosed_ordinaryDiagonal_of_regular F s.val s.property)
  let : R1Space (LeftQuotient Z) := T2Space.r1Space
  let f := splitOrbitTest F s.val u
  have hf : Continuous f := continuous_splitOrbitTest F s.val u
  obtain ⟨A,hA,hfA⟩ := compact_splitOrbitTest F s.val s.property u
  have hc : HasCompactSupport f := HasCompactSupport.of_support_subset_isCompact
    (hA.image (LeftCosetSpace.continuous_mk Z)) hfA
  have hi (v) : Integrable (fun q => (W b v q : ℂ) * f q) νZ :=
    ((Complex.continuous_ofReal.comp (continuous_placeSplitOrbitWeight F hK hρ hmax b v)).mul
      hf).integrable_of_hasCompactSupport hc.mul_left
  unfold weightedSplitOrbitIntegral placeSplitOrbitIntegral
  rw [← integral_finsetSum V (fun v _ => hi v)]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  change (splitOrbitWeight F hK hρ b q : ℂ) * f q = ∑ v ∈ V, (W b v q : ℂ) * f q
  rw [← Finset.sum_mul, ← Complex.ofReal_sum]
  by_cases hq : f q = 0
  · rw [hq, mul_zero, mul_zero]
  have hsum : HasSum (fun v => W b v q) (∑ v ∈ V, W b v q) :=
    hasSum_sum_of_ne_finset_zero fun v hv => hV v hv q hq
  rw [(hasSum_placeSplitOrbitWeight F hK hρ hmax b q).unique hsum]

/-- Both orders of summation are finite, with uniform place support. -/
theorem finite_placeSplitOrbitIntegral (b : H) (νZ : Measure (LeftQuotient Z))
    [IsFiniteMeasureOnCompacts νZ] (u : C_c(↥N, ℂ)) :
    ∃ V : Finset (Place F), (∀ v ∉ V, ∀ s, Iᵥ b νZ u v s = 0) ∧
      ∀ s, I₁ b νZ u s = ∑ v ∈ V, Iᵥ b νZ u v s := by
  obtain ⟨V,hV⟩ := exists_placeSplitOrbitWeight_support F hK hρ hmax b u
  refine ⟨V,?_,fun s => sum_placeSplitOrbitIntegral F hK hρ hmax b νZ u s V
    (fun v hv => hV v hv s)⟩
  intro v hv s
  unfold placeSplitOrbitIntegral
  refine (integral_eq_zero_of_ae ?_)
  refine Eventually.of_forall fun q => ?_
  by_cases hq : splitOrbitTest F s.val u q = 0
  · exact mul_eq_zero_of_right _ hq
  · exact mul_eq_zero_of_left (by rw [hV v hv s q hq, Complex.ofReal_zero]) _

theorem tsum_weightedSplitOrbitIntegral (b : H) (νZ : Measure (LeftQuotient Z))
    [IsFiniteMeasureOnCompacts νZ] (u : C_c(↥N, ℂ)) :
    ∑' s, I₁ b νZ u s = ∑' v, ∑' s, Iᵥ b νZ u v s := by
  obtain ⟨V,hV,he⟩ := finite_placeSplitOrbitIntegral F hK hρ hmax b νZ u
  have hz (v : Place F) (hv : v ∉ V) : (∑' s, Iᵥ b νZ u v s) = 0 := by simp [hV v hv]
  rw [tsum_eq_sum (s := splitPairsOver (S u))
    (fun s hs => (splitOrbitIntegral_support F hK hρ b νZ u s hs).2), tsum_eq_sum hz]
  simp_rw [he, tsum_eq_sum (placeSplitOrbitIntegral_support F hK hρ hmax b νZ u _)]
  exact Finset.sum_comm

variable [MeasurableSpace (AdelicGL.determinantNormOne F 2)]
  [BorelSpace (AdelicGL.determinantNormOne F 2)]
  [LocallyCompactSpace (AdelicGL.determinantNormOne F 2)]
  [SecondCountableTopology (AdelicGL.determinantNormOne F 2)]

/-- Separation of the two-flag term by place in the truncated ordinary kernel. -/
theorem integral_kernel_regularSplit_places
    {μN : Measure (N)} [μN.IsHaarMeasure] [μN.IsMulRightInvariant]
    {μZ : Measure (Z)} [μZ.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μZ]
    {νΔ : Measure (LeftQuotient Δ)} {νZ : Measure (LeftQuotient Z)}
    {νQ : Measure (LeftQuotient Λ)}
    (hνΔ : IsCompatible Δ μN Measure.count νΔ) (hνZ : IsCompatible Z μN μZ νZ)
    (hνQ : IsCompatible Λ μZ Measure.count νQ) (b : H) (u : C_c(↥N, ℂ)) :
    ∀ᶠ R : ℝ in atTop,
      (∫ p in C b R, twistedKernelDiagonal Δ (MonoidHom.id _) (fun _ h => h) u p ∂νΔ) =
        outsideSplitIntegral F νΔ u (C b R) +
          (splitDegreeFactor F νQ : ℂ) * (2 * (R : ℂ) * (∑' s, I₀ νZ u s) - ∑' v, ∑' s, Iᵥ b νZ u v s) / 2 := by
  have := hνZ.regular
  rw [← tsum_weightedSplitOrbitIntegral F hK hρ hmax b νZ u]
  exact integral_kernel_regularSplit F hK hρ hνΔ hνZ hνQ b u

end Langlands.KazhdanPatterson.RankTwoMoments
