import Langlands.Covering.KazhdanPatterson.KPRankTwoJordanPeriodLimit
import Langlands.Covering.KazhdanPatterson.KPRankTwoJordanShiftLimit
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
open Filter
open scoped _root_.Topology CompactlySupported
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} (C : KPTraceCoverData hζ 2 0)
local notation "H" => AdelicGL.determinantNormOne K 2
local notation "Δ" => adelicDeterminantNormOneRational K 2
attribute [local irreducible] family
local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of K)
open _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj
private local instance : IsAffine (GLG).X.left := GroupScheme.GeneralLinear.isAffine_groupScheme (Fin 2) _
private local instance : Smooth (GLG).X.hom := GroupScheme.GeneralLinear.smoothStatement (Fin 2) _
variable {P : Subgroup (AdelicGroupPoints K (GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of K)))}
  (hK : IsIwasawaCompact (Standard.parabolicHom (family K 2).i (family K 2).ν ∅) P)
  (hρ : Function.Bijective (restrictToTorus K (family K 2).i (family K 2).ν ∅))
private local instance : T2Space (H) := (normOneAdelicHomeomorph K 2).symm.toHomeomorph.isEmbedding.t2Space
local notation "J" => splitQuotientCutoff K hK hρ
variable (b : AdelicGroupPoints K (GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of K)))
local notation "Z" => jordanCentralizer K
local notation "D" => jordanCompact K
variable [LocallyCompactSpace (AdelicGL.determinantNormOne K 2)]
  [SecondCountableTopology (AdelicGL.determinantNormOne K 2)]
  [MeasurableSpace (AdelicGL.determinantNormOne K 2)] [BorelSpace (AdelicGL.determinantNormOne K 2)]
  {μN : Measure (AdelicGL.determinantNormOne K 2)} [μN.IsHaarMeasure] [μN.IsMulRightInvariant]
  [MeasurableSpace (Ideles K)] [BorelSpace (Ideles K)]
  (hν : IsCompatible (adelicDeterminantNormOneRational K 2) μN Measure.count (ordinaryPeriodMeasure K 1))
  (m : CommonCentralizerMeasures (adelicDeterminantNormOneRational K 2) (jordanCentralizer K) μN)
  (μI : Measure (Ideles K)) [μI.IsHaarMeasure]
  (μK : Measure (↥(jordanCompact K))) [μK.IsHaarMeasure]
local notation "M" => (jordanIdeleMeasure K μI).prod μK
private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance (i : KTheory.NumberFieldPlace K) :
    IsTopologicalGroup (C.datum.localCocycle i).Extension := C.group i
private local instance : TopologicalSpace C.datum.cocycle.Extension := C.datum.adelicTopology
private local instance : IsTopologicalGroup C.datum.cocycle.Extension :=
  C.datum.adelic_isTopologicalGroup C.levels
local notation "q₀" => QuotientGroup.mk' (kpSplitCentreLift C.datum)
open Langlands.Global.NormOneIdeleClass
variable (w : InfinitePlace K)
private local instance : MeasurableSpace (InfiniteCompletion K w) := borel _
private local instance : BorelSpace (InfiniteCompletion K w) := ⟨rfl⟩
private local instance : MeasurableSpace (↥(normOneIdeles K)) := borel _
private local instance : BorelSpace (↥(normOneIdeles K)) := ⟨rfl⟩
private local instance : MeasurableSpace (Adeles K) := borel _
private local instance : BorelSpace (Adeles K) := ⟨rfl⟩
private local instance : T2Space (Adeles K) := adeles_t2Space K
private local instance : SecondCountableTopology (Adeles K) := adeles_secondCountableTopology K
private local instance : LocallyCompactSpace (Adeles K) := adeles_locallyCompactSpace K
private local instance : LocallyCompactSpace (Ideles K) := Units.isClosedEmbedding_embedProduct.locallyCompactSpace
private local instance : SecondCountableTopology (Ideles K) := by
  have : SecondCountableTopology (Adeles K)ᵐᵒᵖ := MulOpposite.opHomeomorph.symm.secondCountableTopology
  exact Units.isEmbedding_embedProduct.secondCountableTopology
private local instance : CompactSpace (↥D) := isCompact_iff_compactSpace.mp (isCompact_jordanCompact K)
private local instance : SecondCountableTopology (↥D) := Topology.IsEmbedding.subtypeVal.secondCountableTopology
private local instance : T2Space (↥D) := Topology.IsEmbedding.subtypeVal.t2Space
private local instance : BorelSpace (↥D) := inferInstanceAs (BorelSpace {x : H // x ∈ D})
local notation "A" => Adeles K
local notation "Y" => C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum
local notation "ι" => (q₀).comp (NormalizedTwoCocycle.Extension.inl C.datum.cocycle)
local notation "χ" => jordanIdeleTwist C
local notation "β₀" => jordanHeightShift hK hρ b
local notation "O" => ordinaryJordanAdeleTest K
local notation "U₀" => coverJordanAdeleTest C

variable (σ : Measure (InfiniteCompletion K w)) [IsAddHaarMeasure σ]
    (ρ : Measure (Adeles K)) [IsAddHaarMeasure ρ]
local notation "L" => InfiniteCompletion K w
local notation "πw" => infiniteIdeleProjection K w

omit [NumberField K] [LocallyCompactSpace ↥H] [SecondCountableTopology ↥H] [MeasurableSpace ↥H] [BorelSpace ↥H]
  [MeasurableSpace (Ideles K)] [BorelSpace (Ideles K)] in
/-- Local failure of a power at infinity can only occur for a negative real
scalar in degree two. -/
theorem jordan_nonpower_real (hζ : (primitiveRoots n K).Nonempty) {a : Lˣ}
    (ha : ¬ ∃ z : Lˣ, z ^ n = a) :
    n = 2 ∧ ∃ hw : w.IsReal,
      NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal hw a.val < 0 := by
  have aux {F : Type} [Field F] (e : L ≃+* F) (y : F) (hy : y ^ n = e a.val) : False := by
    have he : e.symm y ^ n = a.val := e.injective (by rw [map_pow,e.apply_symm_apply,hy])
    have hn : e.symm y ≠ 0 := by
      intro h
      rw [h,zero_pow (NeZero.ne n)] at he
      exact a.ne_zero he.symm
    exact ha ⟨Units.mk0 _ hn,Units.ext (by rw [Units.val_pow_eq_pow_val]; exact he)⟩
  rcases w.isReal_or_isComplex with hw | hw
  · have h₂ := (eq_one_or_eq_two_of_isReal hζ hw).resolve_left fun h => ha ⟨a,by rw [h,pow_one]⟩
    refine ⟨h₂,hw,?_⟩
    let e := NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal hw
    by_contra! h
    exact aux e (Real.sqrt (e a.val)) (by rw [h₂,Real.sq_sqrt h])
  · let e := NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex hw
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (e a.val) (NeZero.pos n)
    exact (aux e z hz).elim

/-- The exceptional scalars on the covering support at the given infinite place. -/
def jordanNonpowerIndices (U : C_c(Y, ℂ)) : Finset Kˣ :=
  (goodJordanIndices C U).filter fun a => ¬ ∃ z : Lˣ, z ^ n = πw (diagonalUnits K a)

/-- Compact average of the covering test on the adèlic Jordan orbit. -/
def jordanCompactTest (U : C_c(Y, ℂ)) (a : Kˣ) (y : A) : ℂ :=
  ∫ k, U₀ U a (y,k) ∂μK

/-- The finite sum of truncated twisted Mellin integrals at the exceptional scalars. -/
def jordanMellinRemainder (U : C_c(Y, ℂ)) (r : ℝ) : ℂ :=
  ∑ a ∈ jordanNonpowerIndices C w U, jordanTwistedMellin K μI (χ a) (jordanCompactTest C μK U a) r

omit [LocallyCompactSpace ↥H] [SecondCountableTopology ↥H] [MeasurableSpace ↥H] [BorelSpace ↥H]
  [MeasurableSpace (Ideles K)] [BorelSpace (Ideles K)] in
theorem jordanNonpowerIndices_empty (h : n ≠ 2 ∨ ¬ w.IsReal) (U : C_c(Y, ℂ)) :
    jordanNonpowerIndices C w U = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro a ha
  obtain ⟨hn,hw,_⟩ := jordan_nonpower_real w hζ (Finset.mem_filter.mp ha).2
  exact h.elim (· hn) (· hw)

omit [LocallyCompactSpace ↥H] [SecondCountableTopology ↥H] [BorelSpace ↥H]
  [BorelSpace (Ideles K)] [μI.IsHaarMeasure] [μK.IsHaarMeasure] in
theorem jordanLocalRemainder_zero (h : n ≠ 2 ∨ ¬ w.IsReal) (β : (↥D) → ℝ) (U : C_c(Y, ℂ)) (r : ℝ) :
    jordanLocalRemainder C μI μK w β U r = 0 := by
  have he := jordanNonpowerIndices_empty C w h U
  unfold jordanNonpowerIndices at he
  rw [jordanLocalRemainder,he,Finset.sum_empty]

omit [LocallyCompactSpace ↥H] [SecondCountableTopology ↥H] [BorelSpace ↥H]
  [BorelSpace (Ideles K)] [μI.IsHaarMeasure] [μK.IsHaarMeasure] in
theorem jordanMellinRemainder_zero (h : n ≠ 2 ∨ ¬ w.IsReal) (U : C_c(Y, ℂ)) (r : ℝ) :
    jordanMellinRemainder C μI μK w U r = 0 := by
  rw [jordanMellinRemainder,jordanNonpowerIndices_empty C w h U,Finset.sum_empty]

omit [LocallyCompactSpace ↥H] in
/-- The remaining finite sum can be evaluated without the height shift and after
averaging the test over the compact parameter. -/
theorem tendsto_jordanLocalRemainder_sub_mellin {β : (↥D) → ℝ} (hβ : Continuous β) (U : C_c(Y, ℂ)) :
    Tendsto (fun r => jordanLocalRemainder C μI μK w β U r - jordanMellinRemainder C μI μK w U r)
      atTop (𝓝 0) := by
  let T := jordanNonpowerIndices C w U
  have ht (a) (ha : a ∈ T) :
      Tendsto (fun r => jordanTwistedIntegral K μI μK (χ a) β (U₀ U a) r -
        jordanTwistedMellin K μI (χ a) (jordanCompactTest C μK U a) r) atTop (𝓝 0) := by
    have hnp : ¬ ∃ x : Kˣ, x^n = a := by
      rintro ⟨x,rfl⟩
      exact (Finset.mem_filter.mp ha).2 ⟨πw (diagonalUnits K x),by rw [map_pow,map_pow]⟩
    obtain ⟨hf,hc⟩ := coverJordanAdeleTest_continuous_compact C U a
    exact tendsto_jordanTwistedIntegral_sub_mellin K (continuous_jordanIdeleTwist C a)
      (norm_jordanIdeleTwist C a) (jordanIdeleTwist_rational C a) (jordanIdeleTwist_nonpower C hnp)
      (jordanIdeleTwist_split C a) μI μK hβ hf hc
  have he := tendsto_finsetSum T ht
  simp only [Finset.sum_const_zero,Finset.sum_sub_distrib] at he
  exact he

local notation "Λ" => jordanPrimitiveMass μK w σ ρ

include hν m in
/-- Joint Jordan limits with the local nonpower sum expressed by unshifted Mellin integrals. -/
theorem exists_jordanPeriodMellinLimits {R : Set A}
    (hR : IsAddFundamentalDomain (principalAdeles K) R ρ) (hvol : ρ R = 1) :
    ∃ c d : ℂ,
      (∀ F : C_c(↥H, ℂ), (∀ a, JordanArchCancellation K w σ (O F a)) →
        Tendsto (fun r => ordinaryJordanPeriod F (J b r)) atTop
          (𝓝 (c * ∑ a ∈ jordanIndices (ordinaryClasses K F), Λ (O F a)))) ∧
      (∀ U : C_c(Y, ℂ), kpTraceAntiGenuine ι C.ε U →
        (∀ a, (∃ z : (InfiniteCompletion K w)ˣ,
          z ^ n = infiniteIdeleProjection K w (diagonalUnits K a)) →
          JordanArchCancellation K w σ (U₀ U a)) →
        Tendsto (fun r => coverJordanPeriod C U (J b r) - d * jordanMellinRemainder C μI μK w U r) atTop
          (𝓝 (c * ∑ a ∈ goodJordanIndices C U with (∃ x : Kˣ, x^n = a), Λ (U₀ U a)))) := by
  obtain ⟨c,d,ho,hu⟩ := exists_jordanPeriodLimits C hK hρ b hν m μI μK w σ ρ hR hvol
  refine ⟨c,d,ho,fun U ha hf => ?_⟩
  have ht := (hu U ha hf).add ((tendsto_jordanLocalRemainder_sub_mellin C μI μK w
    (continuous_jordanHeightShift hK hρ b) U).const_mul d)
  rw [mul_zero,add_zero] at ht
  exact ht.congr' (Eventually.of_forall fun r => by ring)

end Langlands.KazhdanPatterson.RankTwoMoments
