import Langlands.Covering.KazhdanPatterson.KPJointLatticeAveraging
import Langlands.Covering.KazhdanPatterson.KPJointJordanLogVolume
import Langlands.Analysis.Local.CountQuotientFibration

/-! # Volume of a unit interval in the split degree -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 280000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson.RankTwoMoments
open _root_.MeasureTheory _root_.MeasureTheory.Measure
open Langlands.Global Langlands.Global.NormOneIdeleClass Langlands.Global.AdelicGroupPoints
  Langlands.Global.GeneralLinearGroupPoints Langlands.TraceFormula Langlands.QuotientIntegration Set
open private discrete_subgroupOf from Langlands.Analysis.Local.CountQuotientFibration
open scoped NNReal ENNReal Classical
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

variable (F : Type) [Field F] [NumberField F] (w : InfinitePlace F)
local notation "N" => AdelicGL.determinantNormOne F 2
local notation "Δ" => adelicDeterminantNormOneRational F 2
local notation "Z" => ordinaryDiagonal F
local notation "Λ" => Subgroup.subgroupOf Δ Z
local notation "Γ" => normOnePrincipal F
local notation "Q" => LeftQuotient Λ
local notation "q₀" => splitRatioMap F
local notation "d" => diagonalQuotientDegree F
local notation "A₀" => jordanArchProduct F w
local notation "B" => Metric.ball (0 : InfiniteCompletion F w) 1
local notation "L" => InfiniteCompletion F w
local notation "v" => IdeleAbsoluteValue.full F
local notation "j" => infiniteIdeleInclusion F w
local notation "I" => normOneIdeles F
private local instance : MeasurableSpace (InfiniteCompletion F w) := borel _
private local instance : BorelSpace (InfiniteCompletion F w) := ⟨rfl⟩
private local instance : MeasurableSpace (InfiniteCompletion F w)ˣ := borel _
private local instance : BorelSpace (InfiniteCompletion F w)ˣ := ⟨rfl⟩
private local instance : MeasurableSpace (↥(normOneIdeles F)) := borel _
private local instance : BorelSpace (↥(normOneIdeles F)) := ⟨rfl⟩
private local instance : T2Space (Adeles F) := adeles_t2Space F
private local instance : SecondCountableTopology (Adeles F) := adeles_secondCountableTopology F
private local instance : LocallyCompactSpace (Adeles F) := adeles_locallyCompactSpace F
private local instance : LocallyCompactSpace (Ideles F) := Units.isClosedEmbedding_embedProduct.locallyCompactSpace
private local instance : SecondCountableTopology (Ideles F) := by
  have : SecondCountableTopology (Adeles F)ᵐᵒᵖ := MulOpposite.opHomeomorph.symm.secondCountableTopology
  exact Units.isEmbedding_embedProduct.secondCountableTopology
private local instance : SecondCountableTopology (↥(normOneIdeles F)) :=
  TopologicalSpace.Subtype.secondCountableTopology _
private local instance : LocallyCompactSpace (↥(normOneIdeles F)) :=
  (show IsClosed (I : Set (Ideles F)) from isClosed_singleton.preimage (v).continuous).locallyCompactSpace
private local instance : LocallyCompactSpace (InfiniteCompletion F w)ˣ :=
  IsOpenUnits.isOpenEmbedding_unitsVal.locallyCompactSpace
private local instance : SecondCountableTopology (InfiniteCompletion F w)ˣ := by
  have := infiniteCompletion_secondCountableTopology F w
  exact Units.isEmbedding_val₀.secondCountableTopology
private local instance : T2Space (N) := (normOneAdelicHomeomorph F 2).symm.toHomeomorph.isEmbedding.t2Space
private local instance : Countable Fˣ := Units.val_injective.countable
private local instance : Countable (↥(normOnePrincipal F)) := (jordanPrincipalEquiv F).surjective.countable

variable [MeasurableSpace (Ideles F)] [BorelSpace (Ideles F)]
  [MeasurableSpace (AdelicGL.determinantNormOne F 2)] [BorelSpace (AdelicGL.determinantNormOne F 2)]
  (ν : Measure (↥(normOneIdeles F))) [ν.IsHaarMeasure]
  (σ : Measure (InfiniteCompletion F w)) [σ.IsAddHaarMeasure]
local notation "η" => jordanArchHaar F w σ
local notation "ℓ" => jordanUnitLog F w

/-- The full idèle Haar measure from the norm-one and local Jordan measures. -/
def jointIdeleHaar : Measure (Ideles F) := (ν.prod (η)).map (A₀)
local notation "μ₀" => jointIdeleHaar F w ν σ

/-- Haar measure on the diagonal with the ratio carrying `jointIdeleHaar`. -/
def splitRatioHaar : Measure (↥Z) := ((μ₀).prod ν).map (q₀)

theorem isHaarMeasure_splitRatioHaar : IsHaarMeasure (splitRatioHaar F w ν σ) := by
  have : IsHaarMeasure (μ₀) := isHaarMeasure_map_jordanArchProduct F w ν σ
  exact (splitRatioChart F).isHaarMeasure_map ((μ₀).prod ν)

variable {S : Set (↥(normOneIdeles F))} (hS : IsFundamentalDomain (normOnePrincipal F) S ν) (hm : ν S = 1)
include hS hm

omit [MeasurableSpace (Ideles F)] [BorelSpace (Ideles F)] in
private theorem split_inner_weight (z : Lˣ) {ρ : (↥Z) → ℝ≥0∞}
    (hr : IsNormalizingFunction Λ Measure.count ρ) :
    (∫⁻ x, ∫⁻ y, ρ (q₀ (A₀ (x,z),y)) ∂ν ∂ν) = 1 := by
  let p := fun b : (↥I) × (↥I) => q₀ (A₀ (b.1,z),b.2)
  have hp : Continuous p := (continuous_splitRatioMap F).comp
    (((A₀).continuous.comp (continuous_fst.prodMk continuous_const)).prodMk continuous_snd)
  have h := unitLatticeAveraging_of_mul hS hm
  have : T1Space (Z) := (splitRatioChart F).symm.toHomeomorph.isEmbedding.t1Space
  have : MeasurableSingletonClass (↥Z) := ⟨fun _ => isClosed_singleton.measurableSet⟩
  refine h.normalizer h hr (splitRatioPrincipal F) hp.measurable ?_
  intro a x y
  change q₀ ((a.1.val.val * x.val) * j z,a.2.val * y) =
    q₀ (a.1.val.val,a.2.val) * q₀ (x.val * j z,y)
  rw [← map_mul,mul_assoc]; rfl

private theorem split_weight_interval {ρ : (↥Z) → ℝ≥0∞}
    (hr : IsNormalizingFunction Λ Measure.count ρ) :
    (∫⁻ g, ((diagonalDegree F) ⁻¹' Ioc 0 1).indicator ρ g ∂splitRatioHaar F w ν σ) =
      2 * σ (B) := by
  let f := ((diagonalDegree F) ⁻¹' Ioc 0 1).indicator ρ
  have hf : Measurable f := hr.measurable.indicator
    ((continuous_diagonalDegree F).measurable measurableSet_Ioc)
  have hq := hf.comp (continuous_splitRatioMap F).measurable
  have hg := hq.lintegral_prod_right' (ν := ν)
  have := isHaarMeasure_jordanArchHaar F w σ
  change (∫⁻ g, f g ∂((μ₀).prod ν).map (q₀)) = _
  erw [lintegral_map hf (continuous_splitRatioMap F).measurable,lintegral_prod _ hq.aemeasurable,
    jointIdeleHaar,lintegral_map hg (A₀).continuous.measurable,
    lintegral_prod_symm _ (hg.comp (A₀).continuous.measurable).aemeasurable,
    ← jordanArchHaar_degree_interval F w σ,
    ← lintegral_indicator_one ((continuous_jordanUnitLog F w).measurable measurableSet_Ico)]
  refine lintegral_congr fun z => ?_
  change (∫⁻ x, ∫⁻ y, f (q₀ (A₀ (x,z),y)) ∂ν ∂ν) = _
  have he (x y : I) : q₀ (A₀ (x,z),y) ∈ (diagonalDegree F) ⁻¹' Ioc 0 1 ↔
      z ∈ (ℓ) ⁻¹' Ico (-2) 0 := by
    have hl : splitLog F (A₀ (x,z)) = ℓ z := by
      rw [splitLog,full_jordanArchProduct]; rfl
    simp only [mem_preimage,mem_Ioc,diagonalDegree_splitRatioMap,hl,mem_Ico]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  by_cases hz : z ∈ (ℓ) ⁻¹' Ico (-2) 0
  · simp only [f,Set.indicator_of_mem hz,
      fun x y => Set.indicator_of_mem ((he x y).mpr hz) ρ,Pi.one_apply]
    exact split_inner_weight F w ν hS hm z hr
  · simp only [f,Set.indicator_of_notMem hz,
      fun x y => Set.indicator_of_notMem (mt (he x y).mp hz) ρ,lintegral_zero]

/-- The scalar relating the centralizer Haar measure to ratio coordinates also
relates the degree factor to twice the additive volume of the local ball. -/
theorem exists_splitRatioFactor {μN : Measure (N)}
    (m : CommonCentralizerMeasures Δ Z μN) :
    ∃ c : ℝ≥0, 0 < c ∧ m.centralizer = c • splitRatioHaar F w ν σ ∧
      (splitDegreeFactor F m.rational : ℝ) = c * (2 * σ.real (B)) := by
  have : LocallyCompactSpace (Z) := (splitRatioChart F).symm.toHomeomorph.isClosedEmbedding.locallyCompactSpace
  have : SecondCountableTopology (Z) := (splitRatioChart F).symm.toHomeomorph.isEmbedding.secondCountableTopology
  have : DiscreteTopology (Δ) := kpTraceNormOneRational_discrete F 2
  have : DiscreteTopology (Λ) := discrete_subgroupOf (Δ) (Z)
  have : IsHaarMeasure m.centralizer :=
    { toIsFiniteMeasureOnCompacts := m.finiteOnCompacts
      toIsOpenPosMeasure := m.openPos
      map_mul_left_eq_self z := by
        let := m.rightInvariant
        rw [show (fun y : Z => z * y) = (fun y : Z => y * z) from
          funext (ordinaryDiagonal_commute F z),map_mul_right_eq_self] }
  have := isHaarMeasure_splitRatioHaar F w ν σ
  let c := haarScalarFactor m.centralizer (splitRatioHaar F w ν σ)
  have hc : m.centralizer = c • splitRatioHaar F w ν σ := isMulLeftInvariant_eq_smul _ _
  refine ⟨c,haarScalarFactor_pos_of_isHaarMeasure _ _,hc,?_⟩
  obtain ⟨ρ,hr,hmass⟩ := exists_lattice_weight m.rational_compatible
  have hd := (continuous_diagonalQuotientDegree F).measurable
  have he : (leftQuotientMap (Λ)) ⁻¹' ((d) ⁻¹' Ioc 0 1) = (diagonalDegree F) ⁻¹' Ioc 0 1 := rfl
  rw [splitDegreeFactor,Measure.map_apply hd measurableSet_Ioc,hmass _ (hd measurableSet_Ioc),he,
    hc,lintegral_smul_measure,split_weight_interval F w ν σ hS hm hr]
  change ((c : ℝ≥0∞) * (2 * σ (B))).toReal = _
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.coe_toReal,ENNReal.toReal_ofNat,measureReal_def]

end Langlands.KazhdanPatterson.RankTwoMoments
