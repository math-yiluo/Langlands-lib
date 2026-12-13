import Langlands.BaseChange.Unitary.SimilitudeLeviOrbitalEvaluation

/-! # The common field functionals for all leading blocks -/
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

open MeasureTheory Langlands.GeneralLinear Langlands.Unramified Langlands.TraceFormula
open Langlands.JacquetLanglands (IsRegularSemisimple)
open Langlands.QuotientIntegration Langlands.HarmonicAnalysis

namespace Langlands.BaseChange.Unitary

attribute [local instance high] generalLinearBorel leftQuotientMeasurableSpace
attribute [local instance] generalLinear_borelSpace leftQuotient_borelSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
  LocalFieldTopology.generalLinear_locallyCompactSpace

namespace UnramifiedSimilitudeDatum

open OrbitalMeasuresAt SimilitudeModel

variable {F : Type} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (E : UnramifiedSimilitudeDatum.{0, 0, 0, 0, 0, 0} F n)
  (hE : IsField E.base.M) (w : E.base.unitary.W) {k : ℕ}

local notation "KF" => E.base.unitary.B w
open Langlands.Shimura
open private cyclicNorm_eq_orderedNorm from Langlands.BaseChange.Unitary.SimilitudeSplitNorm

local notation "D" => E.coefficientCoordinates hE w
local notation "σ" => E.coefficientGenerator hE w

private local instance : T2Space KF := (E.base.unitary.localData w).fieldT2

/-- The extension of a field block into the upper coefficient algebra. -/
abbrev leadingExtension (k : ℕ) : GeneralLinear k KF →* GeneralLinear k E.upper.M :=
  Langlands.BaseChange.baseChange KF (D).L k

theorem continuous_leadingExtension (k : ℕ) : Continuous (E.leadingExtension hE w k) := by
  have h (A : UnramifiedEtaleCoordinates (E.base.unitary.B w)) :
      Continuous (Langlands.BaseChange.baseChange KF A.L k) := by
    let := A.linear_locallyCompactSpace k
    let T (i : A.I) : T2Space (A.B i) := (A.localData i).fieldT2
    let : T2Space A.L := inferInstanceAs (T2Space (∀ i, A.B i))
    exact continuous_baseChange_of_continuous_algebraMap A.continuous_algebraMap
  exact h D

include hE w in
theorem continuous_linearBlockAction (k : ℕ) : Continuous (E.linearBlockAction k).toMonoidHom := by
  let := (D).isModuleTopology
  exact continuous_entrywiseAut_of_isModuleTopology σ k

include hE w in
theorem baseLinearLevel_right (k : ℕ) :
    (Measure.haarMeasure (levelPositiveCompacts (E.base.linearBlockLevel k))).IsMulRightInvariant := by
  rw [E.linearBlockHaar_eq_map_base hE w k]
  have := generalLinear_isMulRightInvariant KF k (baseIntegralLinearHaar KF k)
  exact isMulRightInvariant_map _ _

include hE w in
theorem upperLinearLevel_right (k : ℕ) :
    (Measure.haarMeasure (levelPositiveCompacts (E.upper.linearBlockLevel k))).IsMulRightInvariant :=
  (D).integralLinearHaar_isMulRightInvariant k

variable (B : BlockShape n) (r : LeadingBlock B → ℕ)
  (hr : ∀ j : LeadingBlock B, B.size j.val = r j + 1)

local notation "H₀" => ∀ j : LeadingBlock B, GeneralLinear (B.size j.val) E.base.M
local notation "H₁" => ∀ j : LeadingBlock B, GeneralLinear (B.size j.val) E.upper.M

variable (x : ∀ j : LeadingBlock B, GeneralLinear (B.size j.val) E.base.M)
variable (hx : ∀ j : LeadingBlock B, IsRegularSemisimple (E.linearBlockBaseEquiv hE w (B.size j.val) (x j)))
variable (m : ∀ j : LeadingBlock B, FieldOrbit (E.linearBlockBaseEquiv hE w (B.size j.val) (x j)))

/-- Product of field centralizers used for the common leading measure. -/
abbrev LeadingReference (x : H₀) := ∀ j : LeadingBlock B,
  ↥(twistedCentralizer (MonoidHom.id _) (E.linearBlockBaseEquiv hE w (B.size j.val) (x j)))

/-- The product Haar measure on the field centralizers. -/
def leadingReferenceMeasure : Measure (E.LeadingReference hE w B x) :=
  Measure.pi (fun j => (m j).centralizer)

/-- The ordinary transport of the product reference, in leading coordinates. -/
def leadingBaseMap (a : H₀) (t : E.LeadingReference hE w B x) : H₀ :=
  fun j => (a j)⁻¹ * (E.linearBlockBaseEquiv hE w (B.size j.val)).symm (t j).val * a j

/-- The upper transport of the product reference, in leading coordinates. -/
def leadingUpperMap (z : H₁) (t : E.LeadingReference hE w B x) : H₁ :=
  fun j => z j * E.leadingExtension hE w (B.size j.val) (t j).val * (z j)⁻¹

/-- The same functionals are used in both leading evaluations. -/
def leadingFunctional (j : LeadingBlock B) := sphericalOrbital (K := E.base.unitary.B w) (k := B.size j.val) (hx j) (m j) (hr j)

local notation "ε" => E.leadingFunctional hE w B r hr x hx m
local notation "ρ" => E.leadingReferenceMeasure hE w B x m
local notation "L₀" => fun j : LeadingBlock B => E.base.linearBlockLevel (B.size j.val)
local notation "L₁" => fun j : LeadingBlock B => E.upper.linearBlockLevel (B.size j.val)

attribute [local instance] SimilitudeModel.linearSecondCountable

set_option maxHeartbeats 1600000 in
/-- Products of ordinary double cosets evaluate by the common functionals. -/
theorem evaluates_baseLeading (a y : H₀) (ha : ∀ j, y j = (a j)⁻¹ * x j * a j) :
    Evaluates (MonoidHom.id _) (Measure.pi fun j => Measure.haarMeasure
        (levelPositiveCompacts ((L₀) j))) y ((ρ).map (E.leadingBaseMap hE w B x a))
      (fun g : H₀ => fun t => ∏ j, levelDoubleCoset ((L₀) j) (g j) (t j))
      (fun g => ∏ j, (ε) j (E.baseLeadingTest hE w (hr j) (g j))) := by
  let (k : ℕ) : LocallyCompactSpace (GeneralLinear k E.base.M) :=
    (E.linearBlockBaseEquiv hE w k).toHomeomorph.isClosedEmbedding.locallyCompactSpace
  have (j : LeadingBlock B) := E.baseLinearLevel_right hE w (B.size j.val)
  refine evaluates_level_pi (fun j => Measure.haarMeasure (levelPositiveCompacts ((L₀) j)))
    (fun _ => MonoidHom.id _) _ (fun _ => continuous_id) (fun _ _ => rfl) y
    (fun j => (m j).centralizer)
    (fun j t => (a j)⁻¹ * (E.linearBlockBaseEquiv hE w (B.size j.val)).symm t.val * a j)
    ?_ (L₀) (fun j g => (ε) j (E.baseLeadingTest hE w (hr j) g)) ?_
  · intro j
    exact (continuous_const.mul ((E.linearBlockBaseEquiv hE w (B.size j.val)).symm.continuous.comp
      continuous_subtype_val) |>.mul continuous_const).measurable
  · intro j
    apply E.exists_baseLeadingOrbit hE w (hx j) (m j) (hr j) (a j)
    rw [ContinuousMulEquiv.symm_apply_apply, ha j]

set_option maxHeartbeats 1800000 in
/-- Products of upper double cosets evaluate on the transferred tests with the
same functionals after prescribing conjugators of the ordered norms. -/
theorem evaluates_upperLeading (z y : H₁)
    (hz : ∀ j, (z j)⁻¹ * orderedNorm (E.linearBlockAction (B.size j.val)) E.degree (y j) * z j =
      E.linearBlockExtend (B.size j.val) (x j)) :
    Evaluates (E.leadingTwist B) (Measure.pi fun j => Measure.haarMeasure
        (levelPositiveCompacts ((L₁) j))) y ((ρ).map (E.leadingUpperMap hE w B x z))
      (fun g : H₁ => fun t => ∏ j, levelDoubleCoset ((L₁) j) (g j) (t j))
      (fun g => ∏ j, (ε) j (E.transferredLeadingTest hE w (hr j) (g j))) := by
  let (k : ℕ) : LocallyCompactSpace (GeneralLinear k E.upper.M) := (D).linear_locallyCompactSpace k
  have (j : LeadingBlock B) := E.upperLinearLevel_right hE w (B.size j.val)
  refine evaluates_level_pi (fun j => Measure.haarMeasure (levelPositiveCompacts ((L₁) j)))
    (fun j => (E.linearBlockAction (B.size j.val)).toMonoidHom) _
    (fun j => E.continuous_linearBlockAction hE w _) (fun _ _ => rfl) y
    (fun j => (m j).centralizer)
    (fun j t => z j * E.leadingExtension hE w (B.size j.val) t.val * (z j)⁻¹)
    ?_ (L₁) (fun j g => (ε) j (E.transferredLeadingTest hE w (hr j) g)) ?_
  · intro j
    exact (continuous_const.mul ((E.continuous_leadingExtension hE w (B.size j.val)).comp
      continuous_subtype_val) |>.mul continuous_const).measurable
  · intro j
    apply E.exists_upperLeadingOrbit hE w (hx j) (m j) (hr j) (z j)
    rw [E.baseChange_linearBlockBaseEquiv, cyclicNorm_eq_orderedNorm]
    exact hz j

theorem continuous_leadingBaseMap (a : H₀) : Continuous (E.leadingBaseMap hE w B x a) := by
  refine continuous_pi fun j => ?_
  exact (continuous_const.mul ((E.linearBlockBaseEquiv hE w (B.size j.val)).symm.continuous.comp
    (continuous_subtype_val.comp (continuous_apply j)))).mul continuous_const

theorem continuous_leadingUpperMap (z : H₁) : Continuous (E.leadingUpperMap hE w B x z) := by
  refine continuous_pi fun j => ?_
  exact (continuous_const.mul ((E.continuous_leadingExtension hE w (B.size j.val)).comp
    (continuous_subtype_val.comp (continuous_apply j)))).mul continuous_const

/-- The measure common to both evaluations is two-sided Haar. -/
theorem leadingReferenceMeasure_haar : (ρ).IsHaarMeasure ∧ (ρ).IsMulRightInvariant := by
  let C (j : LeadingBlock B) := twistedCentralizer (MonoidHom.id _)
    (E.linearBlockBaseEquiv hE w (B.size j.val) (x j))
  let (j : LeadingBlock B) : LocallyCompactSpace (C j) :=
    (isClosed_twistedCentralizer (MonoidHom.id _) continuous_id _).locallyCompactSpace
  let (j : LeadingBlock B) : SecondCountableTopology (C j) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have (j : LeadingBlock B) := (m j).haar
  have (j : LeadingBlock B) := (m j).rightInvariant
  unfold leadingReferenceMeasure
  exact ⟨inferInstance, inferInstance⟩

/-- If the leading norm fibre is empty, every transferred leading coefficient vanishes. -/
theorem leadingFunctional_prod_eq_zero (h : ¬ (E.leadingNormFibre B x).Nonempty) (g : H₁) :
    (∏ j, (ε) j (E.transferredLeadingTest hE w (hr j) (g j))) = 0 := by
  rw [E.leadingNormFibre_nonempty_iff hE w] at h
  obtain ⟨j, hj⟩ := not_forall.mp h
  exact Finset.prod_eq_zero (Finset.mem_univ j)
    (E.sphericalOrbital_transferred_eq_zero hE w (hx j) (m j) (hr j) hj (g j))

end UnramifiedSimilitudeDatum
end Langlands.BaseChange.Unitary
