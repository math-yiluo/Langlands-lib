import Langlands.Covering.KazhdanPatterson.KPRankTwoJordanCentralizerHaar
import Langlands.Covering.KazhdanPatterson.KPRankTwoJordanQuotientMeasure
import Langlands.Covering.KazhdanPatterson.KPRankTwoJordanOrbitalTest

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 280000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson.RankTwoMoments
open _root_.MeasureTheory _root_.MeasureTheory.Measure
open scoped NNReal ENNReal Classical
open Langlands.TraceFormula Langlands.Global Langlands.QuotientIntegration Langlands.Global.PrimitiveAdelicHeight
  Langlands.Global.AdelicBlockDeterminantCharacter Langlands.Global.GeneralLinearGroupPoints
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

variable (F : Type) [Field F] [NumberField F]
local notation "G" => AdelicGL F 2
local notation "N" => AdelicGL.determinantNormOne F 2
local notation "Z" => jordanCentralizer F
local notation "B" => jordanBorel F
local notation "J" => standardCompact F 2
local notation "a" => jordanSection F
local notation "v" => IdeleAbsoluteValue.full F

/-- The standard compact group inside the determinant-norm-one group. -/
def jordanCompact : Subgroup (↥N) := (J).subgroupOf N
local notation "K" => jordanCompact F

theorem isCompact_jordanCompact : IsCompact (K : Set N) := by
  have hN : IsClosed (N : Set G) := isClosed_singleton.preimage (determinantNorm F 2).continuous
  exact hN.isClosedEmbedding_subtypeVal.isCompact_preimage (isCompact_standardCompact F 2)

theorem jordanBorel_compact (g : N) : ∃ b ∈ B, ∃ k ∈ K, g = b * k := by
  obtain ⟨b,k,hg,hb,hk⟩ := exists_isStandardIwasawaFactorization F 2 g.val
  have hkN : determinantNorm F 2 k = 1 := continuousMonoidHom_eq_one_on_compactSubgroup
    _ (J) (isCompact_standardCompact F 2) hk
  have hbN : determinantNorm F 2 b = 1 := by
    have hgN : determinantNorm F 2 g.val = 1 := g.property
    rwa [hg,map_mul,hkN,mul_one] at hgN
  exact ⟨⟨b,hbN⟩,hb,⟨k,hkN⟩,hk,Subtype.ext hg⟩

/-- The Jordan orbit parametrized by the ratio idèle and the compact factor. -/
def jordanIdeleOrbit : Ideles F × (↥K) → LeftQuotient Z :=
  sectionQuotientMap Z K (fun t => (a t).val)

theorem continuous_jordanIdeleOrbit : Continuous (jordanIdeleOrbit F) :=
  (leftQuotient_isOpenQuotientMap Z).continuous.comp
    (((continuous_subtype_val.comp (continuous_jordanSection F)).comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd))

private local instance : T2Space (N) := (normOneAdelicHomeomorph F 2).symm.toHomeomorph.isEmbedding.t2Space
private local instance : LocallyCompactSpace (Adeles F) := adeles_locallyCompactSpace F
private local instance : SecondCountableTopology (Adeles F) := adeles_secondCountableTopology F
private local instance : T2Space (Adeles F) := adeles_t2Space F
private local instance : SecondCountableTopology (Ideles F) := by
  have : SecondCountableTopology (Adeles F)ᵐᵒᵖ := MulOpposite.opHomeomorph.symm.secondCountableTopology
  exact Units.isEmbedding_embedProduct.secondCountableTopology
private local instance : LocallyCompactSpace (Ideles F) := Units.isClosedEmbedding_embedProduct.locallyCompactSpace

variable [MeasurableSpace (AdelicGL.determinantNormOne F 2)] [MeasurableSpace (Ideles F)]

/-- The norm-weighted multiplicative measure used in the Jordan orbital integral. -/
def jordanIdeleMeasure (μI : Measure (Ideles F)) : Measure (Ideles F) :=
  μI.withDensity (fun t => ((v t : ℝ≥0) : ℝ≥0∞))

variable [LocallyCompactSpace (AdelicGL.determinantNormOne F 2)]
  [SecondCountableTopology (AdelicGL.determinantNormOne F 2)]
  [BorelSpace (AdelicGL.determinantNormOne F 2)] [BorelSpace (Ideles F)]
  {μN : Measure (AdelicGL.determinantNormOne F 2)} [IsHaarMeasure μN]
  (m : CommonCentralizerMeasures (adelicDeterminantNormOneRational F 2) (jordanCentralizer F) μN)
  (μI : Measure (Ideles F)) [IsHaarMeasure μI]
  (μK : Measure (↥(jordanCompact F))) [IsHaarMeasure μK]

private theorem finiteOnCompacts_sFinite {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y]
    [LocallyCompactSpace Y] [SecondCountableTopology Y] (μ : Measure Y)
    [IsFiniteMeasureOnCompacts μ] : SFinite μ := inferInstance

theorem jordanOrbital_eq_map : ∃ c : ℝ≥0, 0 < c ∧ m.orbital =
    c • ((jordanIdeleMeasure F μI).prod μK).map (jordanIdeleOrbit F) := by
  let := m.rightInvariant
  let := m.finiteOnCompacts
  let := m.openPos
  have : IsHaarMeasure m.centralizer :=
    { toIsFiniteMeasureOnCompacts := m.finiteOnCompacts
      toIsOpenPosMeasure := m.openPos
      map_mul_left_eq_self z := by
        have he : (fun y : Z => z * y) = (fun y : Z => y * z) :=
          funext fun y => Subtype.ext (jordanCentralizer_commute F z.property y.property).eq
        rw [he,map_mul_right_eq_self] }
  have : LocallyCompactSpace (Z) := (isClosed_jordanCentralizer F).locallyCompactSpace
  have : SecondCountableTopology (Z) := TopologicalSpace.Subtype.secondCountableTopology (Z : Set N)
  have : SFinite m.centralizer := finiteOnCompacts_sFinite m.centralizer
  exact exists_eq_smul_sectionQuotientMap Z K (fun t => (a t).val) B
    (isClosed_jordanCentralizer F) (isCompact_jordanCompact F) (isClosed_jordanBorel F)
    (jordanBorel_compact F) μN m.centralizer m.orbital m.orbital_compatible μI μK
    (jordanBorelChart F) (fun _ _ => rfl) (jordanBorelHaar_isHaarMeasure F μI m.centralizer)
    (continuous_subtype_val.comp (continuous_jordanSection F)) (fun t => (v t : ℝ≥0))
    (ENNReal.continuous_coe.comp (Units.continuous_val.comp (v).continuous)).measurable
    (jordanCentralizer_map_section F m.centralizer)

/-- A single constant works for all integrable tests on this orbit. -/
theorem jordanOrbital_integral : ∃ c : ℝ≥0, 0 < c ∧ ∀ f : LeftQuotient Z → ℂ,
    Integrable f m.orbital →
    Integrable (f ∘ jordanIdeleOrbit F) ((jordanIdeleMeasure F μI).prod μK) ∧
    (∫ q, f q ∂m.orbital) = (c : ℂ) * ∫ p, f (jordanIdeleOrbit F p) ∂(jordanIdeleMeasure F μI).prod μK := by
  obtain ⟨c,hc,he⟩ := jordanOrbital_eq_map F m μI μK
  have : SecondCountableTopology (K) := TopologicalSpace.Subtype.secondCountableTopology (K : Set N)
  have hπ := (continuous_jordanIdeleOrbit F).measurable
  refine ⟨c,hc,fun f hf => ?_⟩
  rw [he] at hf ⊢
  have hi := hf.smul_measure_nnreal (c := c⁻¹)
  rw [smul_smul,inv_mul_cancel₀ hc.ne',one_smul] at hi
  refine ⟨hi.comp_measurable hπ,?_⟩
  rw [integral_smul_nnreal_measure,integral_map hπ.aemeasurable hi.aestronglyMeasurable]
  simp only [NNReal.smul_def,Complex.real_smul]

end Langlands.KazhdanPatterson.RankTwoMoments
