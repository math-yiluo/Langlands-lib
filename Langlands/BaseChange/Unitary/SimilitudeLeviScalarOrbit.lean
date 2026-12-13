import Langlands.BaseChange.Unitary.SimilitudeLeviScalarFibre

/-! # The common rank-one orbital functional for multiplier tests -/

noncomputable section

open private levelHaar_eq_map_of_mem from Langlands.BaseChange.Unitary.SimilitudeLeviLinearHaar
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000

open MeasureTheory Topology Langlands.GeneralLinear Langlands.Unramified Langlands.TraceFormula
open Langlands.JacquetLanglands (IsRegularSemisimple)
open Langlands.QuotientIntegration Langlands.HarmonicAnalysis Langlands.Shimura
open scoped NNReal

namespace Langlands.BaseChange.Unitary

attribute [local instance high] generalLinearBorel SimilitudeModel.borelMeasurableSpace leftQuotientMeasurableSpace
attribute [local instance] generalLinear_borelSpace SimilitudeModel.borelSpace leftQuotient_borelSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
  SimilitudeModel.linearSecondCountable

private local instance subgroupBorelSpace {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] (H : Subgroup G) : BorelSpace H := Subtype.borelSpace _

private local instance {G : Type*} [Group G] [TopologicalSpace G] [SecondCountableTopology G]
    (H : Subgroup G) : SecondCountableTopology H :=
  TopologicalSpace.Subtype.secondCountableTopology _

namespace UnramifiedSimilitudeDatum

open SimilitudeModel OrbitalMeasuresAt
open KottwitzLocal (isRegularSemisimple_generalLinear_one)
attribute [local instance] LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_sigmaCompactSpace

variable {F : Type} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F] {n : ℕ}
    (E : UnramifiedSimilitudeDatum.{0, 0, 0, 0, 0, 0} F n)
private local instance : T2Space F := (LocalFieldData.ofInstances F).fieldT2
private local instance (j : E.extension.I) : T2Space (E.extension.B j) := (E.extension.localData j).fieldT2
local notation "O" => (LocalFieldData.ofInstances F).Integers
local notation "OL" => E.extension.integralCoefficients
private local instance : SecondCountableTopology F := (LocalFieldData.ofInstances F).secondCountableTopology
private local instance (i : E.extension.I) : SecondCountableTopology (E.extension.B i) :=
  (E.extension.localData i).secondCountableTopology
private local instance : SecondCountableTopology E.extension.L :=
  inferInstanceAs (SecondCountableTopology (∀ i, E.extension.B i))
attribute [local instance] satakeMeasurableUnits satakeBorelUnits satakeSecondCountableUnits
local notation "hop" => (show IsOpen (↑(O) : Set F) from (LocalFieldData.ofInstances F).isOpen_integers)
local notation "hc" => (show IsCompact (↑(O) : Set F) from (LocalFieldData.ofInstances F).isCompact_integers)
local notation "hoL" => E.extension.isOpen_integralCoefficients
local notation "hcL" => E.extension.isCompact_integralCoefficients
local notation "L₀" => multiplierLevel (S := F) O hop hc
local notation "L₁" => multiplierLevel OL hoL hcL
local notation "v" => Units.map (algebraMap F E.extension.L).toMonoidHom
local notation "μ₀" => Measure.haarMeasure (levelPositiveCompacts (L₀))
local notation "μ₁" => Measure.haarMeasure (levelPositiveCompacts (L₁))
local notation "τ" => Units.map E.generator.toRingHom.toMonoidHom
local notation "K" => CharZeroLocalField.padicField F
local notation "e₀" => scalarGeneralLinearEquiv F
local notation "e₁" => scalarGeneralLinearEquiv E.extension.L

/-- The centralizer of the rank-one base element in scalar coordinates. -/
def scalarReferenceEquiv (t : Fˣ) :
    twistedCentralizer (MonoidHom.id _) ((scalarGeneralLinearEquiv F) t) ≃ₜ* Fˣ := by
  have h (a : Fˣ) : (e₀) a ∈ twistedCentralizer (MonoidHom.id _) ((e₀) t) := by
    rw [twistedCentralizer_id, Subgroup.mem_centralizer_singleton_iff, ← map_mul, ← map_mul, mul_comm]
  exact
    { toFun := fun a => (e₀).symm a.val
      invFun := fun a => ⟨(e₀) a, h a⟩
      left_inv := fun a => Subtype.ext ((e₀).apply_symm_apply a.val)
      right_inv := fun a => (e₀).symm_apply_apply a
      map_mul' := fun a b => map_mul (e₀).symm a.val b.val
      continuous_toFun := (e₀).symm.continuous.comp continuous_subtype_val
      continuous_invFun := (e₀).continuous.subtype_mk h }

variable (t : Fˣ) (m : FieldOrbit (scalarGeneralLinearEquiv F t))

/-- The centralizer normalization on the scalar group induced by a field orbit. -/
def scalarReferenceMeasure : Measure Fˣ := m.centralizer.map (scalarReferenceEquiv t)

omit [CharZero F] in
theorem scalarReferenceMeasure_haar : (scalarReferenceMeasure t m).IsHaarMeasure ∧
    (scalarReferenceMeasure t m).IsMulRightInvariant := by
  have := m.haar
  have := m.rightInvariant
  exact ⟨(scalarReferenceEquiv t).isHaarMeasure_map _, isMulRightInvariant_map (scalarReferenceEquiv t) _⟩

local notation "η" => sphericalOrbital («K» := F) (k := 1) (r := 0)
  (isRegularSemisimple_generalLinear_one ((e₀) t)) m rfl

/-- The ordinary scalar orbit evaluates every level coset by the rank-one functional. -/
theorem evaluates_baseMultiplier :
    Evaluates (MonoidHom.id _) (μ₀) t (scalarReferenceMeasure t m)
      (fun a s => levelDoubleCoset (L₀) a s) (fun a => (η) (scalarSphericalTest K a)) := by
  have hμ : (μ₀) = (baseIntegralLinearHaar F 1).map (e₀).symm :=
    levelHaar_eq_map_of_mem _ _ _ _ (integralLinearHaar_integralSubgroup O hop hc)
      (scalarGeneralLinearEquiv_mem_integralSubgroup_iff O)
  obtain ⟨b, hb, hv⟩ := m.exists_transport (e₀).symm (MonoidHom.id _) (fun _ => rfl) hμ
    ((e₀).symm_apply_apply t).symm
  refine ⟨b, hb, fun a => ?_⟩
  have he : levelDoubleCoset (L₀) a ∘ (e₀).symm = sphericalValue 0 (scalarSphericalTest K a) := by
    funext y
    obtain ⟨s, rfl⟩ := (e₀).surjective y
    rw [Function.comp_apply, ContinuousMulEquiv.symm_apply_apply]
    exact (scalarSphericalTest_value K (CharZeroLocalField.topologicalData F) a s).symm
  have h := hv (levelDoubleCoset (L₀) a)
  rw [he] at h
  refine ⟨h.1.mpr ?_, h.2⟩
  have hval : sphericalValue 0 (scalarSphericalTest K a) =
      ⇑(suppliedSphericalTest (CharZeroLocalField.topologicalData F) 0 (scalarSphericalTest K a)) :=
    funext fun _ => (suppliedSphericalTest_apply (CharZeroLocalField.topologicalData F) 0 _ _).symm
  rw [hval]
  exact integrable_fieldOrbit (isRegularSemisimple_generalLinear_one _) m _

variable (A : E.extension.Cycle E.generator E.degree)

/-- Off the scalar norm image the rank-one functional annihilates each transfer. -/
theorem scalarOrbital_transferred_eq_zero (h : ¬ {s | t = E.scalarNorm s}.Nonempty)
    (g : E.extension.Lˣ) : (η) (E.transferredMultiplierTest A g) = 0 := by
  have := m.haar
  have := m.rightInvariant
  exact (E.areConcordant_transferredMultiplierTest A g).1 _ (isRegularSemisimple_generalLinear_one _)
    (mt (E.isNorm_scalarEquiv_iff t).mp h) m.centralizer m.quotient m.compatible

variable [NeZero n]

/-- On the scalar norm fibre the twisted orbit evaluates by the same rank-one
functional applied to the transferred test. -/
theorem evaluates_upperMultiplier {s : E.extension.Lˣ} (hs : t = E.scalarNorm s) :
    Evaluates (τ) (μ₁) s ((scalarReferenceMeasure t m).map (v))
      (fun a y => levelDoubleCoset (L₁) a y) (fun a => (η) (E.transferredMultiplierTest A a)) := by
  let := E.extension.linear_locallyCompactSpace 1
  let := E.extension.linear_secondCountableTopology 1
  let : T2Space E.extension.L := inferInstanceAs (T2Space (∀ j, E.extension.B j))
  have hμ : (μ₁) = (etaleIntegralLinearHaar E.extension 1).map (e₁).symm :=
    levelHaar_eq_map_of_mem _ _ _ _ (integralLinearHaar_integralSubgroup OL hoL hcL)
      (scalarGeneralLinearEquiv_mem_integralSubgroup_iff OL)
  obtain ⟨b, hb, hv⟩ := exists_etaleOrbit E.extension E.cyclic (isRegularSemisimple_generalLinear_one _)
    m (δ := (e₁) s) 1 (by rw [inv_one, one_mul, mul_one, E.cyclicNorm_scalarEquiv, ← hs])
  have he (a : GeneralLinear 1 E.extension.L) :
      (e₁).symm (entrywiseAut E.generator 1 a) = (τ) ((e₁).symm a) := by
    obtain ⟨y, rfl⟩ := (e₁).surjective a
    rw [← E.scalarEquiv_generator, ContinuousMulEquiv.symm_apply_apply, ContinuousMulEquiv.symm_apply_apply]
  obtain ⟨b', hb', hv'⟩ := b.exists_transport (e₁).symm (τ) he hμ ((e₁).symm_apply_apply s).symm
  refine ⟨b', ?_, fun g => ?_⟩
  · have hm : Measurable (⇑(e₁).symm) := (e₁).symm.continuous.measurable
    have hu : Measurable (⇑(v)) := (Units.continuous_map E.extension.continuous_algebraMap).measurable
    have hr : Measurable (⇑(scalarReferenceEquiv t)) := (scalarReferenceEquiv t).continuous.measurable
    have hbc : Continuous (Langlands.BaseChange.baseChange F E.extension.L 1) :=
      continuous_baseChange_of_continuous_algebraMap E.extension.continuous_algebraMap
    simp only [one_mul, inv_one, mul_one] at hb
    rw [hb', scalarReferenceMeasure, Measure.map_map hu hr]
    change b.centralizer.map ((e₁).symm ∘ Subtype.val) = _
    rw [← Measure.map_map hm measurable_subtype_coe, hb]
    have hbmap : Measurable (fun a : twistedCentralizer (MonoidHom.id _) ((e₀) t) =>
        Langlands.BaseChange.baseChange F E.extension.L 1 a.val) := (hbc.comp continuous_subtype_val).measurable
    rw [Measure.map_map hm hbmap]
    apply congrArg (fun f => m.centralizer.map f)
    funext a
    apply (e₁).injective
    change (e₁) ((e₁).symm (Langlands.BaseChange.baseChange F E.extension.L 1 a.val)) =
      (e₁) ((v) ((e₀).symm a.val))
    rw [ContinuousMulEquiv.apply_symm_apply, E.scalarEquiv_baseChange, ContinuousMulEquiv.apply_symm_apply]
  · let f := suppliedSphericalTest (CharZeroLocalField.topologicalData F) 0 (E.transferredMultiplierTest A g)
    have hf : ⇑f = sphericalValue 0 (E.transferredMultiplierTest A g) :=
      funext (suppliedSphericalTest_apply (CharZeroLocalField.topologicalData F) 0 _)
    have h := hv (A.upperSphericalTensor 0 (E.cycleMultiplierTests A g)) f
      (by rw [hf]; exact E.areConcordant_transferredMultiplierTest A g)
    rw [hf] at h
    have hφ : levelDoubleCoset (L₁) g ∘ (e₁).symm = ⇑(A.upperSphericalTensor 0 (E.cycleMultiplierTests A g)) := by
      funext y
      obtain ⟨a, rfl⟩ := (e₁).surjective y
      rw [Function.comp_apply, ContinuousMulEquiv.symm_apply_apply]
      exact E.cycleMultiplierTests_value A g a
    have h' := hv' (levelDoubleCoset (L₁) g)
    rw [hφ] at h'
    exact ⟨h'.1.mpr h.1, h'.2.trans h.2⟩

end UnramifiedSimilitudeDatum
end Langlands.BaseChange.Unitary
