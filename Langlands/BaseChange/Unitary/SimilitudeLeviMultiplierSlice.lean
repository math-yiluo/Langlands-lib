import Langlands.BaseChange.Unitary.SimilitudeLeviMiddleSlice
import Langlands.BaseChange.Unitary.SimilitudeLeviMultiplierTransfer

/-! # The two orbital slices with a final multiplier -/

noncomputable section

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

attribute [local instance high] generalLinearBorel SimilitudeModel.borelMeasurableSpace
attribute [local instance] generalLinear_borelSpace SimilitudeModel.borelSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
  SimilitudeModel.linearSecondCountable

private local instance subgroupBorelSpace {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] (H : Subgroup G) : BorelSpace H := Subtype.borelSpace _

private local instance {G : Type*} [Group G] [TopologicalSpace G] [SecondCountableTopology G]
    (H : Subgroup G) : SecondCountableTopology H :=
  TopologicalSpace.Subtype.secondCountableTopology _

namespace UnramifiedSimilitudeDatum

open SimilitudeModel OrbitalMeasuresAt

variable {F : Type} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
    (E : UnramifiedSimilitudeDatum.{0, 0, 0, 0, 0, 0} F n)
    (hE : IsField E.base.M) (w : E.base.unitary.W) (B : BlockShape n)
    (r : LeadingBlock B → ℕ) (hr : ∀ j : LeadingBlock B, B.size j.val = r j + 1)
    (P : StandardLeviShape E.base.unitary) (hP : ∀ v, P.blocks v = B)
    (hPL : ∀ v, (E.upperLeviShape P).blocks v = B)
    (hB : B.reverse = B) (m : E.base.standardLevi P) (hm : E.base.IsRegularSemisimple m.val)

private local instance : T2Space F := (LocalFieldData.ofInstances F).fieldT2
private local instance (j : E.extension.I) : T2Space (E.extension.B j) := (E.extension.localData j).fieldT2
private local instance : T2Space (E.base.unitary.B w) := (E.base.unitary.localData w).fieldT2

local notation "PL" => E.upperLeviShape P
local notation "O" => (LocalFieldData.ofInstances F).Integers
local notation "hO" => HasCompactPowers.iff_mem_integers (LocalFieldData.ofInstances F)
local notation "OL" => E.extension.integralCoefficients
local notation "hOL" => E.extension.hasCompactPowers_iff

private local instance : SecondCountableTopology F := (LocalFieldData.ofInstances F).secondCountableTopology
private local instance (i : E.extension.I) : SecondCountableTopology (E.extension.B i) :=
  (E.extension.localData i).secondCountableTopology
private local instance : SecondCountableTopology E.extension.L :=
  inferInstanceAs (SecondCountableTopology (∀ i, E.extension.B i))
attribute [local instance] satakeMeasurableUnits satakeBorelUnits satakeSecondCountableUnits

variable (hi : IsEmpty (MiddleBlock B)) {I : Type*} [Fintype I]
local notation "D" => E.base.leviProductEquivMultiplier B P hP hB hi
local notation "U" => E.upper.leviProductEquivMultiplier B PL hPL hB hi
local notation "R" => E.multiplierReferenceEquiv hE w B P hP hB m hi hm
local notation "x" => ((D) m).1
local notation "hop" => (show IsOpen (↑(O) : Set F) from (LocalFieldData.ofInstances F).isOpen_integers)
local notation "hc" => (show IsCompact (↑(O) : Set F) from (LocalFieldData.ofInstances F).isCompact_integers)
local notation "hoL" => E.extension.isOpen_integralCoefficients
local notation "hcL" => E.extension.isCompact_integralCoefficients
local notation "L₀" => multiplierLevel (S := F) O hop hc
local notation "L₁" => multiplierLevel OL hoL hcL
local notation "v" => Units.map (algebraMap F E.extension.L).toMonoidHom

section Tests
variable (ε : ∀ j : LeadingBlock B, SphericalHeckeAlgebra (CharZeroLocalField.padicField (E.base.unitary.B w)) (r j) →ₗ[ℂ] ℂ)

/-- The test on the base multiplier after applying the leading functionals. -/
def baseMultiplierTest (c : I → ℂ) (a : I → E.base.standardLevi P) : SchwartzBruhat Fˣ :=
  levelCombination (L₀) (E.baseMultiplierWeights hE w B r hr P hP hB hi ε c a) (fun j => ((D) (a j)).2)

/-- The test on the upper multiplier after applying the leading functionals. -/
def upperMultiplierTest (c : I → ℂ) (a : I → E.upper.standardLevi PL) : SchwartzBruhat E.extension.Lˣ :=
  levelCombination (L₁) (E.upperMultiplierWeights hE w B r hr P hPL hB hi ε c a) (fun j => ((U) (a j)).2)

end Tests
variable (hx : ∀ j : LeadingBlock B, IsRegularSemisimple (E.linearBlockBaseEquiv hE w (B.size j.val) (((E.base.leviProductEquivMultiplier B P hP hB hi) m).1 j)))
  (l : ∀ j : LeadingBlock B, FieldOrbit (E.linearBlockBaseEquiv hE w (B.size j.val) (((E.base.leviProductEquivMultiplier B P hP hB hi) m).1 j)))
  {q : ℝ≥0} {ρ : Measure (E.base.centralizer m.val)}
  (β : Measure Fˣ) [SigmaFinite β]

local notation "ε" => E.leadingFunctional hE w B r hr (x) hx l
local notation "α" => E.leadingReferenceMeasure hE w B (x) l
/-- The ordinary slice is exactly the base multiplier test. -/
theorem ordinaryMultiplier_slice (hρ : ρ = q • productReference (R) (α) β)
    {y : E.base.standardLevi P} (hy : E.base.IsLeviStablyConjugate P m y)
    {κ : Measure (E.base.standardLevi P)} (ho : E.OrdinaryTransported hm ρ y.val (κ.map Subtype.val))
    (c : I → ℂ) (a : I → E.base.standardLevi P) :
    OrbitalSliceEvaluation (D) (MonoidHom.id _) (E.base.leadingLevelHaar B) y q κ β
      (levelCombination (E.base.leviLevel P) c a) (E.baseMultiplierTest hE w B r hr P hP hB hi (ε) c a) := by
  obtain ⟨z, hz⟩ := E.exists_ordinaryBlockFrame B P hP m y hy
  obtain ⟨g, hg, hs, ho⟩ := ho
  have ha := E.evaluates_baseLeading hE w B r hr (x) hx l (fun j => (z j.val)⁻¹) ((D) y).1
    (fun j => by rw [inv_inv]; exact (hz j.val).symm)
  have he := orbitalSliceEvaluation_of_reference (H := ∀ j : LeadingBlock B, GeneralLinear (B.size j.val) E.base.M)
    («J» := Fˣ) (G := E.base.standardLevi P) (I := I) (B := Fˣ)
    (A := E.LeadingReference hE w B (x)) («R» := ↥(E.base.centralizer m.val)) (M := E.base.G)
    (ι := Subtype.val) (ρ := ρ) (ν := β) (κ := κ) (q := q) (β := β)
  exact he (D) (MonoidHom.id _) (E.base.leadingLevelHaar B) y
    (R) (α) (MeasurableEmbedding.subtype_coe (E.base.isClosed_standardLevi P).measurableSet)
    hρ (E.continuous_leadingBaseMap hE w B (x) (fun j => (z j.val)⁻¹)).measurable
    measurable_id
    (continuous_subtype_val.comp (E.base.centralizerConj hm g hg hs).continuous).measurable
    (E.ordinaryMultiplier_transport hE w B P hP hB m hm hi g hg hs z hz) ho (Measure.map_id.symm) ha
    (E.base.leviLevel P) (L₀) (E.base.levelDoubleCoset_productMultiplier B P hP hB O hO hop hc hi) c a

/-- The twisted slice is the multiplier test with transferred leading coefficients. -/
theorem twistedMultiplier_slice (hρ : ρ = q • productReference (R) (α) β)
    {y : E.upper.standardLevi PL} (hy : E.IsLeviNormOf P m y)
    {κ : Measure (E.upper.standardLevi PL)} (ho : E.TwistedTransported hm ρ y.val (κ.map Subtype.val))
    (c : I → ℂ) (a : I → E.upper.standardLevi PL) :
    OrbitalSliceEvaluation (U) (E.leadingTwist B) (E.upper.leadingLevelHaar B) y q κ (β.map (v))
      (levelCombination (E.upper.leviLevel PL) c a) (E.upperMultiplierTest hE w B r hr P hPL hB hi (ε) c a) := by
  obtain ⟨z, hz⟩ := E.exists_normBlockFrame B P hP hPL m y hy
  obtain ⟨g, hg, hs, ho⟩ := ho
  have ha := E.evaluates_upperLeading hE w B r hr (x) hx l (fun j => z j.val) ((U) y).1
    (fun j => by
      rw [E.upper.leviProductEquivMultiplier_leading, ← hz j.val, MulAut.conj_apply]
      simp only [inv_mul_cancel_left, mul_assoc, inv_mul_cancel, mul_one, E.base.leviProductEquivMultiplier_leading])
  have he := orbitalSliceEvaluation_of_reference (H := ∀ j : LeadingBlock B, GeneralLinear (B.size j.val) E.upper.M)
    («J» := E.extension.Lˣ) (G := E.upper.standardLevi PL) (I := I) (B := Fˣ)
    (A := E.LeadingReference hE w B (x)) («R» := ↥(E.base.centralizer m.val)) (M := E.upper.G)
    (ι := Subtype.val) (ρ := ρ) (ν := β.map (v)) (κ := κ) (q := q) (β := β)
  exact he (U) (E.leadingTwist B) (E.upper.leadingLevelHaar B) y
    (R) (α) (MeasurableEmbedding.subtype_coe (E.upper.isClosed_standardLevi PL).measurableSet)
    hρ (E.continuous_leadingUpperMap hE w B (x) (fun j => z j.val)).measurable
    (show Continuous (⇑(v)) from Units.continuous_map E.extension.continuous_algebraMap).measurable
    (continuous_subtype_val.comp (E.twistedCentralizerConj hm g hg hs).continuous).measurable
    (E.twistedMultiplier_transport hE w B P hP hPL hB m hm hi g hg hs z hz) ho rfl ha
    (E.upper.leviLevel PL) (L₁) (E.upper.levelDoubleCoset_productMultiplier B PL hPL hB OL hOL hoL hcL hi) c a

end UnramifiedSimilitudeDatum
end Langlands.BaseChange.Unitary
