import Langlands.Covering.KazhdanPatterson.KPRankTwoJordanIdeleOrbit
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
open Filter
open scoped _root_.Topology CompactlySupported
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {C : KPTraceCoverData hζ 2 0}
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
local notation "z" => splitHeight K hK hρ
local notation "A₀" => AdelicGroupPoints K GLG
private local instance : T2Space (H) := (normOneAdelicHomeomorph K 2).symm.toHomeomorph.isEmbedding.t2Space
local notation "J" => splitQuotientCutoff K hK hρ
variable (b : AdelicGroupPoints K (GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of K)))
local notation "Z" => jordanCentralizer K
local notation "D" => jordanCompact K
local notation "σ" => jordanSection K
local notation "W" => jordanOrbitalTest hK hρ b

/-- The part of the logarithmic lower bound depending on the compact coordinate. -/
def jordanHeightShift (k : D) : ℝ := 2 * z (translatedBase K b k.val)

theorem continuous_jordanHeightShift : Continuous (jordanHeightShift hK hρ b) := by
  have hz : Continuous (z) := continuous_cutoffCoordinate (family K 2).maximalSplit hK hρ
    (borelRoot K).val (corootVector (family K 2).coroots (borelRoot K).val)
  exact continuous_const.mul (hz.comp ((continuous_translatedBase K b).comp continuous_subtype_val))

theorem jordanSection_height (t : Ideles K) (g : H) :
    z (translatedBase K b ((σ t).val * g)) = z (translatedBase K b g) - splitLog K t / 2 := by
  rw [translatedBase_mul]
  change z ((adelicHomeomorph K 2).symm (diagonalMatrixUnits (Adeles K) (jordanDiagonal K t)) * _) = _
  rw [cutoffCoordinate_diagonal]
  let s := splitIdele K (-(splitLog K t) / 2)
  change (splitLog K s - splitLog K (s * t)) / 2 + _ = _
  rw [splitLog_mul]
  ring

/-- Truncation of a test on the idèle and compact coordinates. -/
def jordanIdeleCutoff (β : (↥D) → ℝ) (φ : Ideles K × (↥D) → ℂ) (r : ℝ)
    (p : Ideles K × (↥D)) : ℂ :=
  if β p.2 - 2 * r ≤ splitLog K p.1 then φ p else 0

/-- Evaluation of a conjugator test on the orbit representatives. -/
def jordanSectionTest (v : H → ℂ) (p : Ideles K × (↥D)) : ℂ := v ((σ p.1).val * p.2.val)

local notation "β₀" => jordanHeightShift hK hρ b
local notation "T" => jordanIdeleCutoff β₀

theorem jordanOrbitalTest_comp {v : H → ℂ} (hv : ∀ y : Z, ∀ g, v (y.val * g) = v g) (r : ℝ) :
    W v r ∘ jordanIdeleOrbit K = T (jordanSectionTest v) r := by
  funext p
  change W v r (leftQuotientMap Z ((σ p.1).val * p.2.val)) = _
  rw [jordanOrbitalTest_mk _ _ _ hv,jordanSection_height]
  unfold jordanIdeleCutoff jordanSectionTest jordanHeightShift
  exact if_congr (by constructor <;> intro h <;> linarith) rfl rfl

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

omit [μN.IsMulRightInvariant] in
/-- The rational volume and the normalization of orbit measure are independent of the test. -/
theorem exists_jordanIdeleCutoff_formula : ∃ c : ℂ, ∀ v : H → ℂ,
    (∀ y : Z, ∀ g, v (y.val * g) = v g) → ∀ r : ℝ, Integrable (W v r) m.orbital →
    Integrable (T (jordanSectionTest v) r) (M) ∧
    m.orbitalTerm (W v r) = c * ∫ p, T (jordanSectionTest v) r p ∂(M) := by
  obtain ⟨c,_,hc⟩ := jordanOrbital_integral K m μI μK
  refine ⟨(m.rational Set.univ).toReal * (c : ℂ),fun v hv r hr => ?_⟩
  obtain ⟨hi,he⟩ := hc _ hr
  rw [← jordanOrbitalTest_comp hK hρ b hv]
  refine ⟨hi,?_⟩
  rw [CommonCentralizerMeasures.orbitalTerm,he,mul_assoc]
  rfl

private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance (i : KTheory.NumberFieldPlace K) :
    IsTopologicalGroup (C.datum.localCocycle i).Extension := C.group i
private local instance : TopologicalSpace C.datum.cocycle.Extension := C.datum.adelicTopology
private local instance : IsTopologicalGroup C.datum.cocycle.Extension :=
  C.datum.adelic_isTopologicalGroup C.levels
local notation "q₀" => QuotientGroup.mk' (kpSplitCentreLift C.datum)

include hν m in
/-- Both finite Jordan sums in the same truncated idèle coordinates, with integrability
for each summand. The normalization does not depend on the compactly supported tests. -/
theorem exists_jordanPeriods_idele : ∃ c : ℂ,
    (∀ F : C_c(↥H, ℂ), ∀ᶠ r : ℝ in atTop,
      (∀ a ∈ jordanIndices (ordinaryClasses K F),
        Integrable (T (jordanSectionTest (ordinaryJordanTest F a)) r) (M)) ∧
      ordinaryJordanPeriod F (J b r) = c * ∑ a ∈ jordanIndices (ordinaryClasses K F),
        ∫ p, T (jordanSectionTest (ordinaryJordanTest F a)) r p ∂(M)) ∧
    (∀ U : C_c(C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum, ℂ),
      kpTraceAntiGenuine ((q₀).comp (NormalizedTwoCocycle.Extension.inl C.datum.cocycle)) C.ε U →
      ∀ᶠ r : ℝ in atTop,
      (∀ a ∈ goodJordanIndices C U,
        Integrable (T (jordanSectionTest (coverConjugatorTest C (jordanElement a) U)) r) (M)) ∧
      coverJordanPeriod C U (J b r) = c * ∑ a ∈ goodJordanIndices C U,
        ∫ p, T (jordanSectionTest (coverConjugatorTest C (jordanElement a) U)) r p ∂(M)) := by
  obtain ⟨c,hc⟩ := exists_jordanIdeleCutoff_formula hK hρ b m μI μK
  have hfin := jordanMeasures_finite K m
  refine ⟨c,fun F => ?_,fun U hu => ?_⟩
  · filter_upwards [eventually_ordinaryJordanPeriod_orbital hK hρ b hν m hfin F,
      (eventually_all_finset (jordanIndices (ordinaryClasses K F))).mpr
        (fun a _ => eventually_ordinaryJordanClass hK hρ b hν m hfin F a)] with r he hr
    have h (a) (ha : a ∈ jordanIndices (ordinaryClasses K F)) :=
      hc _ (ordinaryJordanTest_invariant F a) r (hr a ha).1
    rw [he,Finset.mul_sum]
    exact ⟨fun a ha => (h a ha).1, Finset.sum_congr rfl fun a ha => (h a ha).2⟩
  · filter_upwards [eventually_coverJordanPeriod_orbital hK hρ b hν m hfin hu,
      (eventually_all_finset (goodJordanIndices C U)).mpr
        (fun a ha => eventually_coverJordanClass hK hρ b hν m hfin U a (Finset.mem_filter.mp ha).2)] with r he hr
    have h (a) (ha : a ∈ goodJordanIndices C U) :=
      hc _ (coverJordanTest_invariant U a (Finset.mem_filter.mp ha).2) r (hr a ha).1
    rw [he,Finset.mul_sum]
    exact ⟨fun a ha => (h a ha).1, Finset.sum_congr rfl fun a ha => (h a ha).2⟩

end Langlands.KazhdanPatterson.RankTwoMoments
