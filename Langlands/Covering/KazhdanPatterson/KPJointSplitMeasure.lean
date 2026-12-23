import Langlands.Covering.KazhdanPatterson.KPJointSplitChart
import Langlands.Covering.KazhdanPatterson.KPRankTwoJordanIdeleOrbit
import Langlands.Covering.KazhdanPatterson.KPRankTwoSplitAffineOrbit

/-! # The split orbital measure in shear coordinates -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 280000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson.RankTwoMoments
open _root_.MeasureTheory _root_.MeasureTheory.Measure
open scoped NNReal ENNReal Classical
open Langlands.QuotientIntegration Langlands.CompactFactorization

section Descent
variable {G X : Type*} [Group G] (Z K : Subgroup G) (a : X → G)

private theorem quotient_mul_left (z : Z) (g : G) :
    leftQuotientMap Z (z.val * g) = leftQuotientMap Z g := by
  apply Quotient.sound
  apply QuotientGroup.rightRel_apply.mpr
  simp [mul_inv_rev]

variable
  [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (LeftQuotient Z)] [BorelSpace (LeftQuotient Z)]
  [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]

/-- When the subgroup coordinate comes first, integration along its fibres
removes it without a change of density in the remaining variables. -/
theorem exists_eq_smul_leftFibre (B : Subgroup G)
    (hZ : IsClosed (Z : Set G)) (hK : IsCompact (K : Set G)) (hB : IsClosed (B : Set G))
    (hBK : ∀ g : G, ∃ b ∈ B, ∃ k ∈ K, g = b * k)
    (μG : Measure G) [IsHaarMeasure μG] (μZ : Measure Z) [IsMulRightInvariant μZ]
    [IsFiniteMeasureOnCompacts μZ] [IsOpenPosMeasure μZ] [SFinite μZ] (ν : Measure (LeftQuotient Z))
    (hν : IsCompatible Z μG μZ ν) (μX : Measure X) [SFinite μX]
    (μK : Measure K) [IsHaarMeasure μK] (e : (↥Z) × X ≃ₜ (↥B))
    (he : ∀ z x, (e (z,x)).val = z.val * a x) (heμ : IsHaarMeasure ((μZ.prod μX).map e))
    (ha : Continuous a) :
    ∃ c : ℝ≥0, 0 < c ∧ ν = c • (μX.prod μK).map (sectionQuotientMap Z K a) := by
  have : LocallyCompactSpace Z := hZ.locallyCompactSpace
  have : LocallyCompactSpace B := hB.locallyCompactSpace
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have : SecondCountableTopology Z := TopologicalSpace.Subtype.secondCountableTopology (Z : Set G)
  have : SecondCountableTopology B := TopologicalSpace.Subtype.secondCountableTopology (B : Set G)
  have : SecondCountableTopology K := TopologicalSpace.Subtype.secondCountableTopology (K : Set G)
  obtain ⟨c,hc,hG⟩ := exists_pos_eq_smul_map_mul_prod μG B hB K hK hBK ((μZ.prod μX).map e) μK
  obtain ⟨r,_,hr,_⟩ := exists_continuous_isNormalizingFunction Z hZ μZ
  let ρ : G → ℝ≥0∞ := fun g => r g
  change IsNormalizingFunction Z μZ ρ at hr
  have hq : Measurable (leftQuotientMap Z) := (leftQuotient_isOpenQuotientMap Z).continuous.measurable
  have hπ : Measurable (sectionQuotientMap Z K a) := hq.comp
    ((ha.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)).measurable
  have hmul : Measurable (fun p : (↥B) × (↥K) => p.1.val * p.2.val) :=
    ((continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)).measurable
  refine ⟨c,hc,Measure.ext_of_lintegral _ fun φ hφ => ?_⟩
  let f : G → ℝ≥0∞ := fun g => φ (leftQuotientMap Z g) * ρ g
  have hf : Measurable f := (hφ.comp hq).mul hr.measurable
  rw [hν.lintegral_eq_lintegral_mul_comp hZ hr hφ]
  change (∫⁻ g, f g ∂μG) = _
  erw [hG,lintegral_smul_measure,lintegral_smul_measure,lintegral_map hf hmul,lintegral_map hφ hπ,
    lintegral_prod_symm _ (hf.comp hmul).aemeasurable,lintegral_prod_symm _ (hφ.comp hπ).aemeasurable]
  refine congrArg (fun t : ℝ≥0∞ => c • t) (lintegral_congr fun k => ?_)
  have hfk : Measurable (fun b : B => f (b.val * k.val)) :=
    hf.comp (continuous_subtype_val.mul_const _).measurable
  erw [lintegral_map hfk e.continuous.measurable,
    lintegral_prod_symm _ (hfk.comp e.continuous.measurable).aemeasurable]
  refine lintegral_congr fun x => ?_
  simp only [Function.comp_apply, f, he, mul_assoc, quotient_mul_left, sectionQuotientMap]
  have hm : Measurable fun z : Z => ρ (z.val * (a x * k.val)) :=
    hr.measurable.comp (continuous_subtype_val.mul_const _).measurable
  rw [lintegral_const_mul _ hm,hr.lintegral_eq_one,mul_one]

end Descent

open Langlands.TraceFormula Langlands.Global Langlands.Global.GeneralLinearGroupPoints
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

variable (F : Type) [Field F] [NumberField F]
local notation "N" => AdelicGL.determinantNormOne F 2
local notation "A" => Adeles F
local notation "Z" => ordinaryDiagonal F
local notation "K" => jordanCompact F
local notation "B" => jordanBorel F
local notation "U" => fun x : A => normOneShear F (Multiplicative.ofAdd x)

/-- Representatives of the left diagonal quotient from shear and compact coordinates. -/
def splitShearOrbit : Adeles F × (↥K) → LeftQuotient Z :=
  sectionQuotientMap Z K (U)

theorem continuous_splitShearOrbit : Continuous (splitShearOrbit F) :=
  (leftQuotient_isOpenQuotientMap Z).continuous.comp
    (((continuous_normOneShear F).comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd))

private local instance : T2Space (N) := (normOneAdelicHomeomorph F 2).symm.toHomeomorph.isEmbedding.t2Space
private local instance : LocallyCompactSpace (Adeles F) := adeles_locallyCompactSpace F
private local instance : SecondCountableTopology (Adeles F) := adeles_secondCountableTopology F

variable [LocallyCompactSpace (AdelicGL.determinantNormOne F 2)]
  [SecondCountableTopology (AdelicGL.determinantNormOne F 2)]
  [MeasurableSpace (AdelicGL.determinantNormOne F 2)] [BorelSpace (AdelicGL.determinantNormOne F 2)]
  [MeasurableSpace (Adeles F)] [BorelSpace (Adeles F)]
  {μN : Measure (AdelicGL.determinantNormOne F 2)} [IsHaarMeasure μN]
  (m : CommonCentralizerMeasures (adelicDeterminantNormOneRational F 2) (ordinaryDiagonal F) μN)
  (μA : Measure (Adeles F)) [IsAddHaarMeasure μA]
  (μK : Measure (↥(jordanCompact F))) [IsHaarMeasure μK]

private theorem sFinite_of_locallyCompact {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y]
    [LocallyCompactSpace Y] [SecondCountableTopology Y] (μ : Measure Y)
    [IsFiniteMeasureOnCompacts μ] : SFinite μ := inferInstance

theorem splitOrbital_eq_map : ∃ c : ℝ≥0, 0 < c ∧ m.orbital =
    c • (μA.prod μK).map (splitShearOrbit F) := by
  let := m.rightInvariant
  let := m.finiteOnCompacts
  let := m.openPos
  have : IsHaarMeasure m.centralizer :=
    { toIsFiniteMeasureOnCompacts := m.finiteOnCompacts
      toIsOpenPosMeasure := m.openPos
      map_mul_left_eq_self z := by
        have he : (fun y : Z => z * y) = (fun y : Z => y * z) :=
          funext fun y => ordinaryDiagonal_commute F z y
        rw [he,map_mul_right_eq_self] }
  have hZ := isClosed_ordinaryDiagonal_of_regular F ![1,-1] (by
    intro i j hij
    fin_cases i <;> fin_cases j <;> (first | rfl | norm_num [Units.ext_iff] at hij))
  have : LocallyCompactSpace (Z) := hZ.locallyCompactSpace
  have : SecondCountableTopology (Z) := TopologicalSpace.Subtype.secondCountableTopology (Z : Set N)
  have : SFinite m.centralizer := sFinite_of_locallyCompact m.centralizer
  exact exists_eq_smul_leftFibre Z K (U) B hZ (isCompact_jordanCompact F)
    (isClosed_jordanBorel F) (jordanBorel_compact F) μN m.centralizer m.orbital m.orbital_compatible
    μA μK (splitBorelChart F) (fun _ _ => rfl) (splitBorelChart_haar F m.centralizer μA)
    (continuous_normOneShear F)

/-- The same Haar constant is used for every integrable function on the diagonal quotient. -/
theorem splitOrbital_integral : ∃ c : ℝ≥0, 0 < c ∧ ∀ f : LeftQuotient Z → ℂ,
    Integrable f m.orbital → Integrable (f ∘ splitShearOrbit F) (μA.prod μK) ∧
    (∫ q, f q ∂m.orbital) = (c : ℂ) * ∫ p, f (splitShearOrbit F p) ∂μA.prod μK := by
  obtain ⟨c,hc,he⟩ := splitOrbital_eq_map F m μA μK
  have : SecondCountableTopology (K) := TopologicalSpace.Subtype.secondCountableTopology (K : Set N)
  have hπ := (continuous_splitShearOrbit F).measurable
  refine ⟨c,hc,fun f hf => ?_⟩
  rw [he] at hf ⊢
  have hi := hf.smul_measure_nnreal (c := c⁻¹)
  rw [smul_smul,inv_mul_cancel₀ hc.ne',one_smul] at hi
  refine ⟨hi.comp_measurable hπ,?_⟩
  rw [integral_smul_nnreal_measure,integral_map hπ.aemeasurable hi.aestronglyMeasurable]
  simp only [NNReal.smul_def,Complex.real_smul]

end Langlands.KazhdanPatterson.RankTwoMoments
