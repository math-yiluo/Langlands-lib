import Langlands.Covering.KazhdanPatterson.KPJointJordanRoots
import Langlands.Covering.KazhdanPatterson.KPJointEllipticSupport
import Langlands.Covering.KazhdanPatterson.KPRankTwoJordanMellinTest
import Langlands.TraceFormula.GeneralLinearInductionTraceComparisonProof

/-! # The common index set for exceptional Jordan and elliptic terms -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
set_option Elab.async false
namespace Langlands.KazhdanPatterson.RankTwoMoments
open _root_.MeasureTheory Global KTheory GlobalClassFieldTheory.Reciprocity KPArchRadial
open scoped Classical CompactlySupported
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Global.RestrictionSplitCentre Langlands.TraceFormula GeneralLinearGroupPoints
  Langlands.QuotientIntegration JacquetLanglands KTheory
attribute [local instance] trivialCoefficientAction
open GeneralLinear (scalar)
open scoped commutatorElement
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
    {hζ : (primitiveRoots n K).Nonempty} (C : KPTraceCoverData hζ 2 0)
local notation "D" => C.datum
local notation "E" => (D).cocycle.Extension
local notation "M" => E ⧸ kpSplitCentreLift D
local notation "hrs" => Nat.succ_ne_zero 1
local notation "p" => kpSplitCentreQuotientProjection D hrs
local notation "q" => QuotientGroup.mk' (kpSplitCentreLift D)
local notation "σ" => C.rationalLift
local notation "N" => AdelicGL.determinantNormOne K 2
private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance (i : KTheory.NumberFieldPlace K) :
    IsTopologicalGroup (C.datum.localCocycle i).Extension := C.group i
private local instance : TopologicalSpace C.datum.cocycle.Extension := C.datum.adelicTopology
private local instance : IsTopologicalGroup C.datum.cocycle.Extension :=
  C.datum.adelic_isTopologicalGroup C.levels
local notation "hop" => kpSplitCentreQuotientProjection_isOpenQuotientMap D C.levels C.proj hrs
local notation "τ" => (q).comp σ
local notation "A" => Adeles K
local notation "P" => kpNumberFieldAdelicProjection D
open NormalizedTwoCocycle.Extension (inl projection)
local notation "hσ" => WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ 0 C.hc C.ρ C.hJ
  C.s C.hs C.hcoeff C.hTor
local notation "S" => jordanSection K
local notation "H" => jordanCompact K
local notation "i" => inl (D).cocycle
local notation "ι" => (q).comp (i)
local notation "χ" => jordanIdeleTwist C

/-- In degree two every lifted rational Jordan element is good. -/
theorem good_jordanElement_two (hn : n = 2) (a : Kˣ) :
    IsGoodCoverElement P (σ (jordanElement a)) := by
  intro y hy
  have hc : Commute (P y) (AdelicGL.rational K 2 (scalar a)) := (adelic_scalar_central a _).symm
  have h1 : Commute (P y) (splitShear 1) := by
    rw [hσ,jordanElement,map_mul,rational_splitShear,map_one] at hy
    unfold Commute SemiconjBy at hy
    rwa [← mul_assoc,hc.eq,mul_assoc,mul_assoc,mul_right_inj] at hy
  have hs : Commute y (σ (splitShear 1)) := by
    have h := good_jordanElement_power C 1 y
    simp only [one_pow,jordanElement,map_one,one_mul] at h
    apply h
    rw [hσ,rational_splitShear,map_one]
    exact h1
  have hz : Commute (σ (scalar a)) y := by
    rw [← jordanScalarSymbol_eq_one_iff]
    obtain ⟨t,ht⟩ := (mem_jordanCoordinates_range_iff _).mpr h1
    apply jordanScalarSymbol_det_power C a (t := t.1)
    rw [← ht, hn]
    apply Units.ext
    change (jordanCoordinates t).val.det = _
    rw [jordanCoordinates_val, Matrix.det_fin_two, Units.val_pow_eq_pow_val]
    simp [sq]
  rw [jordanElement,map_mul]
  exact hz.symm.mul_right hs

variable {𝕜 : Type} [RCLike 𝕜] (q₀ : ArchimedeanPlaceModel K 𝕜)
local notation "w" => q₀.place
local notation "L" => InfiniteCompletion K w
local notation "η" => fun a : Kˣ => infiniteIdeleProjection K w (diagonalUnits K a)

/-- Rational parameters with nonsquare image in the selected completion. -/
def exceptionalScalars : Set Kˣ := {a | ¬ IsSquare ((η) a).val}

theorem exceptionalScalars_iff (a : Kˣ) :
    a ∈ exceptionalScalars q₀ ↔
      ¬ IsSquare (q₀.ringEquiv (algebraMap K (KTheory.placeCompletion K (.inr w)) (a : K))) := by
  change (¬ IsSquare ((η) a).val) ↔ ¬ IsSquare (q₀.ringEquiv ((η) a).val)
  apply not_congr
  constructor
  · rintro ⟨r,hr₁⟩
    exact ⟨_,by rw [hr₁,map_mul]⟩
  · rintro ⟨r,hr₁⟩
    exact ⟨q₀.ringEquiv.symm r,q₀.ringEquiv.injective (by rw [map_mul,RingEquiv.apply_symm_apply,hr₁])⟩

theorem exceptionalScalars_global {a : Kˣ} (ha : a ∈ exceptionalScalars q₀) : ¬ IsSquare (a : K) := by
  rintro ⟨r,hr₁⟩
  apply (exceptionalScalars_iff q₀ a).mp ha
  rw [hr₁,map_mul,map_mul]
  exact ⟨_,rfl⟩

theorem exceptionalScalars_nonpower (hζ : (primitiveRoots n K).Nonempty) (he : Even n) (a : Kˣ) :
    a ∈ exceptionalScalars q₀ ↔ ¬ ∃ z : Lˣ, z ^ n = (η) a := by
  constructor
  · intro ha
    rintro ⟨z,hz⟩
    apply ha
    rw [← hz,Units.val_pow_eq_pow_val]
    obtain ⟨k,rfl⟩ := he
    rw [pow_add]
    exact ⟨_,rfl⟩
  · intro h
    have hn := (jordan_nonpower_real w hζ h).1
    rintro ⟨r,hr₁⟩
    have hr₁₀ : r ≠ 0 := by
      intro h0
      rw [h0,zero_mul] at hr₁
      exact ((η) a).ne_zero hr₁
    exact h ⟨Units.mk0 _ hr₁₀, Units.ext (by rw [Units.val_pow_eq_pow_val,hn,sq]; exact hr₁.symm)⟩

theorem exceptionalScalars_empty (hζ : (primitiveRoots n K).Nonempty) (he : Even n)
    (h : n ≠ 2 ∨ ¬ q₀.place.IsReal) : exceptionalScalars q₀ = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro a ha
  obtain ⟨hn,hw,_⟩ := jordan_nonpower_real w hζ ((exceptionalScalars_nonpower q₀ hζ he a).mp ha)
  exact h.elim (· hn) (· hw)

private local instance : T2Space N := (normOneAdelicHomeomorph K 2).symm.toHomeomorph.isEmbedding.t2Space
private local instance : SecondCountableTopology (AdelicGL K 2) := (kpTrace_adelic_topology K 2).2.2.1
private local instance : SecondCountableTopology N := Topology.IsEmbedding.subtypeVal.secondCountableTopology
private local instance : LocallyCompactSpace N := (kpTrace_adelic_topology K 2).2.2.2
variable [MeasurableSpace (AdelicGL.determinantNormOne K 2)] [BorelSpace (AdelicGL.determinantNormOne K 2)]
    (μ : Measure (AdelicGL.determinantNormOne K 2)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    [MeasurableSpace (Ideles K)] [BorelSpace (Ideles K)]
    (μI : Measure (Ideles K)) [μI.IsHaarMeasure]
    (μK : Measure (↥(jordanCompact K))) [μK.IsHaarMeasure]

omit [MeasurableSpace (N)] [BorelSpace (N)] [MeasurableSpace (Ideles K)] [BorelSpace (Ideles K)] in
private theorem sum_restrict (f : Kˣ → ℂ) (I₀ : Finset Kˣ) (hs : ∀ a ∈ I₀, a ∈ exceptionalScalars q₀)
    (hz : ∀ a ∈ exceptionalScalars q₀, a ∉ I₀ → f a = 0) :
    HasSum (fun a : exceptionalScalars q₀ => f a.val) (∑ a ∈ I₀, f a) := by
  have h : HasSum ((exceptionalScalars q₀).indicator f) (∑ a ∈ I₀, f a) := by
    rw [← Finset.sum_congr rfl (show ∀ a ∈ I₀, (exceptionalScalars q₀).indicator f a = f a from
      fun a ha => Set.indicator_of_mem (hs a ha) _)]
    apply hasSum_sum_of_ne_finset_zero
    intro a ha
    by_cases h : a ∈ exceptionalScalars q₀
    · rw [Set.indicator_of_mem h, hz a h ha]
    · rw [Set.indicator_of_notMem h]
  exact hasSum_subtype_iff_indicator.mpr h

omit [MeasurableSpace (Ideles K)] [BorelSpace (Ideles K)] in
theorem exceptional_elliptic_hasSum (F : C_c(↥N, ℂ)) :
    HasSum (fun a : exceptionalScalars q₀ => ordinaryRegularTerm F μ (traceZeroClass a.val))
      (∑ a ∈ locallyEllipticParameters q₀ F, ordinaryRegularTerm F μ (traceZeroClass a)) := by
  apply sum_restrict q₀ (fun a => ordinaryRegularTerm F μ (traceZeroClass a))
  · exact fun a ha => (exceptionalScalars_iff q₀ a).mpr (Finset.mem_filter.mp ha).2
  intro a ha hm
  unfold ordinaryRegularTerm
  split
  · next h =>
      apply TwistedGeometricMeasures.term_eq_zero
      intro g
      by_contra hg
      apply hm
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_preimage.mpr ?_,
        exceptionalScalars_global q₀ ha⟩,(exceptionalScalars_iff q₀ a).mp ha⟩
      exact (finite_ordinaryClassSupport K F).mem_toFinset.mpr ⟨h.choose,h.choose_spec.2,g,hg⟩
  · rfl

omit [MeasurableSpace (N)] [BorelSpace (N)] [MeasurableSpace (Ideles K)] [BorelSpace (Ideles K)] in
private theorem coverJordanTest_unsupported (U : C_c(M, ℂ)) (hu : kpTraceAntiGenuine ι C.ε U)
    (a : Kˣ) (ha : a ∉ jordanIndices (coveringClasses C U)) : coverJordanAdeleTest C U a = 0 := by
  apply ((denseRange_idele_val K).prodMap (denseRange_id (X := ↥H))).equalizer
    (coverJordanAdeleTest_continuous_compact C U _).1 continuous_const
  funext ⟨t,k⟩
  change coverJordanAdeleTest C U a (t.val,k) = 0
  have ht : χ a t ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_jordanIdeleTwist]; exact one_ne_zero)
  refine (mul_eq_zero.mp ?_).resolve_left ht
  rw [← coverJordanAdeleTest_idele C hu]
  by_contra hn
  exact ha (mem_jordanIndices.mpr ((finite_coverClassSupport C U).mem_toFinset.mpr
    ⟨jordanElement a,rfl,Function.surjInv (hop).surjective ((S t).val * k.val),hn⟩))

omit [BorelSpace (AdelicGL.determinantNormOne K 2)] [BorelSpace (Ideles K)]
  [μI.IsHaarMeasure] [μK.IsHaarMeasure] in
theorem exceptional_mellin_hasSum (he : Even n) (U : C_c(M, ℂ)) (hu : kpTraceAntiGenuine ι C.ε U) :
    HasSum (fun a : exceptionalScalars q₀ => jordanMellinValue K μI (χ a.val) (jordanCompactTest C μK U a.val))
      (jordanMellinConstant C μI μK w U) := by
  apply sum_restrict q₀ (fun a => jordanMellinValue K μI (χ a) (jordanCompactTest C μK U a))
  · exact fun a ha => (exceptionalScalars_nonpower q₀ hζ he a).mpr (Finset.mem_filter.mp ha).2
  intro a ha hm
  have hn := (exceptionalScalars_nonpower q₀ hζ he a).mp ha
  have hg := good_jordanElement_two C (jordan_nonpower_real w hζ hn).1 a
  have hz := coverJordanTest_unsupported C U hu a (fun h => hm
    (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨h,hg⟩,hn⟩))
  have h0 : jordanTwistedMellin K μI (χ a) (jordanCompactTest C μK U a) = fun _ => 0 := by
    funext r
    simp [jordanTwistedMellin,jordanCompactTest,hz]
  rw [jordanMellinValue,h0]
  exact tendsto_const_nhds.limUnder_eq

end Langlands.KazhdanPatterson.RankTwoMoments
