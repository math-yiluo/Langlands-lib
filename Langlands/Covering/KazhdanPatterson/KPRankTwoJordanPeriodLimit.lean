import Langlands.Covering.KazhdanPatterson.KPRankTwoJordanArchTwist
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

/-- Integral of the local primitive over all additive and compact parameters. -/
def jordanPrimitiveMass (f : A × (↥D) → ℂ) : ℂ :=
  ∫ k, ∫ x, jordanArchPrimitive K w σ f (x,k) ∂ρ ∂μK

/-- The remaining covering sum at scalars that are not powers in the chosen completion. -/
def jordanLocalRemainder (β : (↥D) → ℝ) (U : C_c(Y, ℂ)) (r : ℝ) : ℂ :=
  ∑ a ∈ goodJordanIndices C U with
    ¬ ∃ z : (InfiniteCompletion K w)ˣ, z ^ n = infiniteIdeleProjection K w (diagonalUnits K a),
    ∫ p, jordanTwistedCutoff K (χ a) β (U₀ U a) r p ∂(M)

omit [LocallyCompactSpace ↥H] [SecondCountableTopology ↥H] [MeasurableSpace ↥H] [BorelSpace ↥H]
  [MeasurableSpace (Ideles K)] [BorelSpace (Ideles K)] in
private theorem ordinary_idele_cutoff (F : H → ℂ) (a : Kˣ) (r : ℝ) :
    jordanIdeleCutoff β₀ (jordanSectionTest (ordinaryJordanTest F a)) r =
      jordanArchCutoff K β₀ (O F a) r := by
  funext p
  simp only [jordanIdeleCutoff,jordanArchCutoff,ordinaryJordanAdeleTest_idele]

omit [LocallyCompactSpace ↥H] [SecondCountableTopology ↥H] [MeasurableSpace ↥H] [BorelSpace ↥H]
  [MeasurableSpace (Ideles K)] [BorelSpace (Ideles K)] in
private theorem cover_idele_cutoff {U : Y → ℂ} (hu : kpTraceAntiGenuine ι C.ε U) (a : Kˣ) (r : ℝ) :
    jordanIdeleCutoff β₀ (jordanSectionTest (coverConjugatorTest C (jordanElement a) U)) r =
      jordanTwistedCutoff K (χ a) β₀ (U₀ U a) r := by
  funext p
  simp only [jordanIdeleCutoff,jordanTwistedCutoff,jordanArchCutoff,
    coverJordanAdeleTest_idele C hu,mul_ite,mul_zero]

local notation "Λ" => jordanPrimitiveMass μK w σ ρ
local notation "E" => jordanLocalRemainder C μI μK w β₀

include hν m in
/-- The two periods have the same normalization on primitive masses. On the cover,
only global powers enter that sum, and local nonpowers are kept separately. -/
theorem exists_jordanPeriodLimits {R : Set A}
    (hR : IsAddFundamentalDomain (principalAdeles K) R ρ) (hvol : ρ R = 1) :
    ∃ c d : ℂ,
      (∀ F : C_c(↥H, ℂ), (∀ a, JordanArchCancellation K w σ (O F a)) →
        Tendsto (fun r => ordinaryJordanPeriod F (J b r)) atTop
          (𝓝 (c * ∑ a ∈ jordanIndices (ordinaryClasses K F), Λ (O F a)))) ∧
      (∀ U : C_c(Y, ℂ), kpTraceAntiGenuine ι C.ε U →
        (∀ a, (∃ z : (InfiniteCompletion K w)ˣ,
          z ^ n = infiniteIdeleProjection K w (diagonalUnits K a)) →
          JordanArchCancellation K w σ (U₀ U a)) →
        Tendsto (fun r => coverJordanPeriod C U (J b r) - d * E U r) atTop
          (𝓝 (c * ∑ a ∈ goodJordanIndices C U with (∃ x : Kˣ, x^n = a), Λ (U₀ U a)))) := by
  obtain ⟨ν,B,hH,hB,hv⟩ := exists_jordanNormOneHaar K
  obtain ⟨c,_,hl⟩ := exists_tendsto_jordanArchCutoff K w σ μI ν μK ρ hB hv hR hvol
  obtain ⟨d,ho,hu⟩ := exists_jordanPeriods_idele (C := C) hK hρ b hν m μI μK
  have hβ := continuous_jordanHeightShift hK hρ b
  refine ⟨d * (c : ℂ),d,fun F hf => ?_,fun U ha hf => ?_⟩
  · have he := ho F
    simp_rw [ordinary_idele_cutoff] at he
    rw [mul_assoc,Finset.mul_sum]
    refine Tendsto.congr' (he.mono fun r hr => hr.2.symm) (Tendsto.const_mul d ?_)
    apply tendsto_finsetSum
    intro a ha
    obtain ⟨h₁,h₂⟩ := ordinaryJordanAdeleTest_continuous_compact K F a
    exact hl _ _ hβ h₁ h₂ (hf a) (he.mono fun _ hr => hr.1 a ha)
  · have he := hu U ha
    simp_rw [cover_idele_cutoff C hK hρ b ha] at he
    rw [mul_assoc,Finset.sum_filter,Finset.mul_sum]
    let G := goodJordanIndices C U
    let T := fun a => jordanTwistedCutoff K (χ a) β₀ (U₀ U a)
    let L := fun a => ∃ z : (InfiniteCompletion K w)ˣ,
      z ^ n = infiniteIdeleProjection K w (diagonalUnits K a)
    have ht : Tendsto (fun r => ∑ a ∈ G, if L a then ∫ p, T a r p ∂(M) else 0) atTop
        (𝓝 (∑ a ∈ G, (c : ℂ) * (if ∃ x : Kˣ, x^n = a then Λ (U₀ U a) else 0))) := by
      apply tendsto_finsetSum
      intro a hga
      obtain ⟨h₁,h₂⟩ := coverJordanAdeleTest_continuous_compact C U a
      have hi : ∀ᶠ r in atTop, Integrable (T a r) (M) := he.mono fun _ hr => hr.1 a hga
      by_cases hp : ∃ x : Kˣ, x ^ n = a
      · obtain ⟨x,rfl⟩ := hp
        have hpow : L (x^n) := ⟨infiniteIdeleProjection K w (diagonalUnits K x),by rw [map_pow,map_pow]⟩
        have ht' : T (x^n) = jordanArchCutoff K β₀ (U₀ U (x^n)) := by
          funext r p
          simp [T,jordanTwistedCutoff,jordanIdeleTwist_power]
        rw [ht'] at hi
        simp only [ite_eq_left hpow,ite_eq_left (show ∃ y : Kˣ, y ^ n = x^n from ⟨x,rfl⟩),ht']
        exact hl _ _ hβ h₁ h₂ (hf _ hpow) hi
      rw [ite_eq_right hp,mul_zero]
      by_cases hz : L a
      · simp only [ite_eq_left hz]
        obtain ⟨z,hz⟩ := hz
        exact tendsto_jordanTwistedCutoff K w σ μI ν (χ a) (jordanIdeleTwist_split C a)
          (jordanArchTwist_of_power C w hz) (continuous_jordanIdeleTwist C a)
          (norm_jordanIdeleTwist C a) (jordanIdeleTwist_rational C a) (jordanIdeleTwist_nonpower C hp)
          μK ρ hB hv hR hvol hβ h₁ h₂ (hf a ⟨z,hz⟩) hi
      · simp only [ite_eq_right hz]
        exact tendsto_const_nhds
    refine (ht.const_mul d).congr' ?_
    filter_upwards [he] with r hr
    unfold jordanLocalRemainder
    rw [hr.2,← mul_sub,Finset.sum_filter,← Finset.sum_sub_distrib]
    apply congrArg (d * ·)
    apply Finset.sum_congr rfl
    intro a _
    let u := ∫ p, T a r p ∂(M)
    change (if L a then u else 0) = u - (if ¬ L a then u else 0)
    by_cases hz : L a <;> simp [hz]

end Langlands.KazhdanPatterson.RankTwoMoments
