import Langlands.Covering.KazhdanPatterson.KPAffineComparisonPair
import Langlands.BaseChange.CentralCharacterOrbitalDensity
import Langlands.BaseChange.CyclicInductionKappaLiftSupercuspidalReduction
import Langlands.BaseChange.OrbitalMeasureExistence
import Langlands.BaseChange.TraceDistributionHaarScaling
import Langlands.BaseChange.TwistedSupercuspidalEllipticNonvanishingReduction
import Langlands.JacquetLanglands.UnitarizableEssentiallySquareIntegrable

/-! # Supercuspidal representations detected by the auxiliary tests -/

noncomputable section
namespace Langlands.KazhdanPatterson
open MeasureTheory GeneralLinear JacquetLanglands BaseChange HarmonicAnalysis
open Classification (HasScalarCharacter)
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_totallyDisconnectedSpace
  LocalFieldTopology.generalLinear_secondCountableTopology

/-- Every auxiliary selector detects a square-integrable supercuspidal representation
for every Haar measure, with scalar action trivial on the roots. -/
def KPAuxiliaryTraceStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] {m n : ℕ} (f : SchwartzBruhat (GeneralLinear (m+1) F)),
    IsKPAuxiliarySelector n f →
    letI : MeasurableSpace (GeneralLinear (m+1) F) := borel _
    haveI : BorelSpace (GeneralLinear (m+1) F) := ⟨rfl⟩
    ∃ (π : SmoothRep.{0,0,0} ℂ (GeneralLinear (m+1) F)) (ω : Fˣ →* ℂˣ),
      π.representation.IsIrreducible ∧ IsSupercuspidal π.representation ∧
      IsOpen (ω.ker : Set Fˣ) ∧ (∀ z : Fˣ, ‖(ω z : ℂ)‖ = 1) ∧
      HasScalarCharacter π.representation scalar ω ∧ (∀ a : rootsOfUnity n F, ω a.val = 1) ∧
      ∃ hs : IsSquareIntegrable π.representation,
        ∀ (μ : Measure (GeneralLinear (m+1) F)) [μ.IsHaarMeasure],
          Character.distribution μ π.representation hs.isAdmissible f ≠ 0

set_option maxHeartbeats 800000 in
theorem kpAuxiliaryTrace : KPAuxiliaryTraceStatement := by
  intro F _ _ _ _ _ m n f hf
  let : MeasurableSpace (GeneralLinear (m+1) F) := borel _
  have : BorelSpace (GeneralLinear (m+1) F) := ⟨rfl⟩
  let μ : Measure (GeneralLinear (m+1) F) := Measure.haar
  have : μ.IsHaarMeasure := by unfold μ; infer_instance
  obtain ⟨⟨g,hg⟩,ho,ht⟩ := hf
  obtain ⟨hreg,_,horg⟩ := ho g (by rw [hg]; exact one_ne_zero)
  obtain ⟨⟨μg,hg1,hg2⟩,hq⟩ := (orbitalMeasureExistence F F 1 1 (m+1) isCyclicAlgebra_one μ μ).1 g hreg.1
  obtain ⟨ν,hν⟩ := hq μg
  obtain ⟨W,_,_,ρ,ha,hi,hp,hd⟩ : ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W)
      (ρ : Representation ℂ (GeneralLinear (m+1) F) W) (ha : IsAdmissible ρ),
      ρ.IsIrreducible ∧ IsTemperedRep ρ ∧ Character.distribution μ ρ ha f ≠ 0 := by
    by_contra! h
    exact horg μ μg ν hν (orbitalIntegral_eq_zero_of_temperedTraces (Nat.succ_pos m) μ f
      (fun W wg wm ρ ha hi hp => h W wg wm ρ ha hi hp) g hreg.1 μg ν hν)
  let := centralQuotientMeasurableSpace F (m+1)
  have := centralQuotientBorelSpace F (m+1)
  obtain ⟨η,hη⟩ := exists_isHaarMeasure_centralQuotient F (m+1)
  obtain ⟨_,c,_⟩ := hp η
  let ω := c.character.comp scalarToCenter
  have hact : HasScalarCharacter ρ scalar ω := fun z v => c.acts (scalarToCenter z) v
  obtain ⟨hsc,hroot⟩ := ht W ρ ha hi ω hact μ hd
  have hop : IsOpen (ω.ker : Set Fˣ) :=
    c.isOpen_ker.preimage (scalarContinuous.continuous.subtype_mk _)
  have hess : IsEssentiallySquareIntegrable ρ := by
    obtain ⟨t,_,hs⟩ := exists_isSquareIntegrable_realPowerTwist (Nat.succ_pos m) ρ hi hsc
    rw [determinantNorm_ofInstances_eq] at hs
    exact ⟨-t, by rw [neg_neg]; exact hs⟩
  have : Nontrivial W := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (GeneralLinear (m+1) F)) ρ.asModule
  have hs := hess.isSquareIntegrable_of_unitaryCentralCharacter (Nat.succ_pos m) c
  refine ⟨SmoothRep.of ρ ha.1,ω,hi,hsc,hop,fun z => c.norm_eq_one (scalarToCenter z),hact,hroot,hs,?_⟩
  intro μ' _ hz
  apply hd
  have he := distribution_smul_measure μ' ρ ha (Measure.haarScalarFactor μ μ') f
  have he' : Character.distribution μ ρ ha f =
      (Measure.haarScalarFactor μ μ' : ℂ) * Character.distribution μ' ρ ha f := by
    simpa only [← Measure.isMulLeftInvariant_eq_smul μ μ'] using he
  exact he'.trans (mul_eq_zero_of_right _ hz)

end Langlands.KazhdanPatterson
