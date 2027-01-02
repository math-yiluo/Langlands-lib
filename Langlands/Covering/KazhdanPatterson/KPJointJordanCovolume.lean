import Langlands.Covering.KazhdanPatterson.KPJointLatticeAveraging
import Langlands.Analysis.Local.CountQuotientFibration

/-! # Covolume of the rational Jordan centralizer -/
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

variable (F : Type) [Field F] [NumberField F]
local notation "N" => AdelicGL.determinantNormOne F 2
local notation "Δ" => adelicDeterminantNormOneRational F 2
local notation "Z" => jordanCentralizer F
local notation "Λ" => Subgroup.subgroupOf Δ Z
local notation "Γ" => normOnePrincipal F
local notation "v" => IdeleAbsoluteValue.full F
local notation "I" => normOneIdeles F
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
private local instance : T2Space (N) := (normOneAdelicHomeomorph F 2).symm.toHomeomorph.isEmbedding.t2Space
private local instance : Countable Fˣ := Units.val_injective.countable
private local instance : Countable (↥(normOnePrincipal F)) := (jordanPrincipalEquiv F).surjective.countable
local notation "A" => Adeles F
local notation "P" => principalAdeles F
local notation "J" => jordanNormOne F
local notation "R₀" => kpTraceNormOneEmbedding F 2
private local instance : MeasurableSpace (Adeles F) := borel _
private local instance : BorelSpace (Adeles F) := ⟨rfl⟩
private local instance : MeasurableSpace (Multiplicative (Adeles F)) := borel _
private local instance : BorelSpace (Multiplicative (Adeles F)) := ⟨rfl⟩
private local instance : SecondCountableTopology (Multiplicative (Adeles F)) :=
  adeles_secondCountableTopology F
private local instance : Countable (↥(principalAdeles F)) :=
  (Equiv.ofInjective (Global.diagonal F)
    (NumberField.AdeleRing.algebraMap_injective (NumberField.RingOfIntegers F) F)).surjective.countable

private theorem jordanNormOne_rational (a : Fˣ) (b : F) :
    (J ((jordanPrincipalEquiv F a).val,Global.diagonal F b)).val =
      R₀ (jordanCoordinates (a,Multiplicative.ofAdd b)) :=
  Subtype.ext (rational_jordanCoordinates F a b).symm

/-- Principal scalar and principal shear parameters for the rational Jordan subgroup. -/
def jordanPrincipalPair : (↥Γ) × (↥P) ≃ (↥Λ) :=
  Equiv.ofBijective (fun p => ⟨J (p.1.val,p.2.val),by
    obtain ⟨a,ha⟩ := (jordanPrincipalEquiv F).surjective p.1
    obtain ⟨b,hb⟩ := p.2.property
    refine ⟨jordanCoordinates (a,Multiplicative.ofAdd b),?_⟩
    rw [← ha,← hb]
    exact (rational_jordanCoordinates F a b)⟩) (by
      constructor
      · intro p q h
        have he := (jordanNormOne_bijective F).injective (congrArg Subtype.val h)
        exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (Subtype.ext (congrArg Prod.snd he))
      · intro x
        obtain ⟨g,hg⟩ := x.property
        have h : g ∈ jordanCoordinates.range := by
          rw [mem_jordanCoordinates_range_iff]
          apply AdelicGL.rational_injective F 2
          have he : AdelicGL.rational F 2 g = x.val.val.val := hg
          rw [map_mul,map_mul,rational_splitShear,map_one,he]
          exact ((mem_jordanCentralizer F x.val.val).mp x.val.property).eq
        obtain ⟨⟨a,b⟩,rfl⟩ := h
        refine ⟨(jordanPrincipalEquiv F a,⟨Global.diagonal F b.toAdd,b.toAdd,rfl⟩),
          Subtype.ext (Subtype.ext ?_)⟩
        exact (jordanNormOne_rational F a b.toAdd).trans (Subtype.ext hg))

variable [MeasurableSpace (AdelicGL.determinantNormOne F 2)] [BorelSpace (AdelicGL.determinantNormOne F 2)]
  [LocallyCompactSpace (AdelicGL.determinantNormOne F 2)] [SecondCountableTopology (AdelicGL.determinantNormOne F 2)]
  (ν : Measure (↥(normOneIdeles F))) [ν.IsHaarMeasure]
  (ρ : Measure (Adeles F)) [ρ.IsAddHaarMeasure]

/-- Product Haar measure in scalar and additive coordinates. -/
def jointJordanHaar : Measure (↥Z) := (ν.prod ρ).map (J)

private theorem baire_of_local (X : Type) [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] : BaireSpace X := inferInstance

omit [SecondCountableTopology ↥N] in
theorem isHaarMeasure_jointJordanHaar : IsHaarMeasure (jointJordanHaar F ν ρ) := by
  have : LocallyCompactSpace (Z) := (isClosed_jordanCentralizer F).locallyCompactSpace
  have : T2Space (Z) := (Topology.IsEmbedding.subtypeVal (p := fun x : N => x ∈ Z)).t2Space
  have : LocallyCompactSpace (Multiplicative A) := adeles_locallyCompactSpace F
  let ρ' : Measure (Multiplicative A) := ρ
  have : IsHaarMeasure ρ' :=
    { toIsFiniteMeasureOnCompacts := (inferInstance : IsFiniteMeasureOnCompacts ρ)
      toIsOpenPosMeasure := (inferInstance : IsOpenPosMeasure ρ)
      map_mul_left_eq_self x := map_add_left_eq_self ρ x.toAdd }
  let f : (↥I) × Multiplicative A →* (↥Z) :=
    MonoidHom.mk' (fun x => J (x.1,x.2.toAdd)) fun x y =>
      Subtype.ext (Subtype.ext (map_mul jordanCoordinates (x.1.val,x.2) (y.1.val,y.2)))
  have hf : Continuous f := continuous_jordanNormOne F
  have hb : Function.Bijective f := jordanNormOne_bijective F
  have : BaireSpace (Z) := baire_of_local (↥Z)
  let e : (↥I) × Multiplicative A ≃ₜ* (↥Z) :=
    { MulEquiv.ofBijective f hb with
      continuous_toFun := hf
      continuous_invFun := (Equiv.ofBijective f hb).continuous_symm_iff.mpr
        (f.isOpenMap_of_sigmaCompact hb.surjective hf) }
  exact e.isHaarMeasure_map (ν.prod ρ')

private theorem singleton_borel (X : Type) [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] : MeasurableSingletonClass X := inferInstance

omit [LocallyCompactSpace ↥N] [SecondCountableTopology ↥N] in
private theorem jordan_normalizer {S : Set (↥I)} (hS : IsFundamentalDomain Γ S ν) (hm : ν S = 1)
    {R : Set A} (hR : IsAddFundamentalDomain P R ρ) (hv : ρ R = 1)
    {f : (↥Z) → ℝ≥0∞} (hf : IsNormalizingFunction Λ Measure.count f) :
    (∫⁻ z, f z ∂jointJordanHaar F ν ρ) = 1 := by
  have : T2Space (Z) := (Topology.IsEmbedding.subtypeVal (p := fun x : N => x ∈ Z)).t2Space
  have : MeasurableSingletonClass (↥Z) := singleton_borel (↥Z)
  have h := unitLatticeAveraging_of_mul hS hm
  have k := unitLatticeAveraging_of_add hR hv
  have hj := (continuous_jordanNormOne F).measurable
  unfold jointJordanHaar
  erw [lintegral_map hf.measurable hj,lintegral_prod _ (hf.measurable.comp hj).aemeasurable]
  refine h.normalizer k hf (jordanPrincipalPair F) hj ?_
  intro a x y
  exact Subtype.ext (Subtype.ext (map_mul jordanCoordinates
    (a.1.val.val,Multiplicative.ofAdd a.2.val) (x.val,Multiplicative.ofAdd y)))

/-- With scalar and additive covolumes one, the mass of the rational quotient
recovers precisely the scalar of the chosen Jordan centralizer measure. -/
theorem exists_jointJordanFactor {S : Set (↥I)} (hS : IsFundamentalDomain Γ S ν) (hm : ν S = 1)
    {R : Set A} (hR : IsAddFundamentalDomain P R ρ) (hv : ρ R = 1)
    {μN : Measure (N)} (m : CommonCentralizerMeasures Δ Z μN) :
    ∃ c : ℝ≥0, 0 < c ∧ m.centralizer = c • jointJordanHaar F ν ρ ∧ m.rational univ = (c : ℝ≥0∞) := by
  have : LocallyCompactSpace (Z) := (isClosed_jordanCentralizer F).locallyCompactSpace
  have : T2Space (Z) := (Topology.IsEmbedding.subtypeVal (p := fun x : N => x ∈ Z)).t2Space
  have : SecondCountableTopology (Z) := TopologicalSpace.Subtype.secondCountableTopology (Z : Set N)
  have : DiscreteTopology (Δ) := kpTraceNormOneRational_discrete F 2
  have : DiscreteTopology (Λ) := discrete_subgroupOf (Δ) (Z)
  have : IsHaarMeasure m.centralizer :=
    { toIsFiniteMeasureOnCompacts := m.finiteOnCompacts
      toIsOpenPosMeasure := m.openPos
      map_mul_left_eq_self z := by
        let := m.rightInvariant
        rw [show (fun y : Z => z * y) = (fun y : Z => y * z) from
          funext fun y => Subtype.ext (jordanCentralizer_commute F z.property y.property).eq,
          map_mul_right_eq_self] }
  have := isHaarMeasure_jointJordanHaar F ν ρ
  let c := haarScalarFactor m.centralizer (jointJordanHaar F ν ρ)
  have hc : m.centralizer = c • jointJordanHaar F ν ρ := isMulLeftInvariant_eq_smul _ _
  refine ⟨c,haarScalarFactor_pos_of_isHaarMeasure _ _,hc,?_⟩
  obtain ⟨f,hf,h⟩ := exists_lattice_weight m.rational_compatible
  rw [h _ MeasurableSet.univ,preimage_univ,indicator_univ,hc,lintegral_smul_measure,
    jordan_normalizer F ν ρ hS hm hR hv hf]
  exact mul_one _

end Langlands.KazhdanPatterson.RankTwoMoments
