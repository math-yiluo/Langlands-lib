import Langlands.BaseChange.Unitary.SimilitudeLeviLeadingData
import Langlands.BaseChange.Unitary.SimilitudeLeviMultiplierMatching
import Langlands.BaseChange.Unitary.SimilitudeRegularLeviProductMatching

/-! # Regular matching on a proper standard Levi in the field case -/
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
    (P : StandardLeviShape E.base.unitary) (hP : ∀ v, P.blocks v = B)
    (hPL : ∀ v, (E.upperLeviShape P).blocks v = B)
    (hB : B.reverse = B) (m : E.base.standardLevi P) (hm : E.base.IsRegularSemisimple m.val)

private local instance : T2Space F := (LocalFieldData.ofInstances F).fieldT2
private local instance (j : E.extension.I) : T2Space (E.extension.B j) := (E.extension.localData j).fieldT2
private local instance : T2Space (E.base.unitary.B w) := (E.base.unitary.localData w).fieldT2
private local instance : SecondCountableTopology F := (LocalFieldData.ofInstances F).secondCountableTopology
private local instance (i : E.extension.I) : SecondCountableTopology (E.extension.B i) :=
  (E.extension.localData i).secondCountableTopology
private local instance : SecondCountableTopology E.extension.L :=
  inferInstanceAs (SecondCountableTopology (∀ i, E.extension.B i))
attribute [local instance] satakeMeasurableUnits satakeBorelUnits satakeSecondCountableUnits
open KottwitzLocal (isRegularSemisimple_generalLinear_one)
attribute [local instance] LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_sigmaCompactSpace

variable (hi : IsEmpty (MiddleBlock B))
local notation "D" => E.base.leviProductEquivMultiplier B P hP hB hi
local notation "PL" => E.upperLeviShape P
local notation "l" => E.leadingFieldOrbits hE w B P hP m hm

include hE w hP hPL hB hi in
private theorem leviSum_eq_multiplier
    (ρ : Measure (E.base.centralizer m.val)) (hρ : ρ.IsHaarMeasure)
    {I I' : Type*} [Fintype I] [Fintype I'] (c : I → ℂ) (a : I → E.base.standardLevi P)
    (d : I' → ℂ) (b : I' → E.upper.standardLevi PL)
    (h : IsLeviNormPair E P (levelCombination (E.base.leviLevel P) c a)
      (levelCombination (E.upper.leviLevel PL) d b))
    {z z' : ℂ} (hz : E.OrdinaryLeviSum P m hm ρ (levelCombination (E.base.leviLevel P) c a) z)
    (hz' : E.TwistedLeviSum P m hm ρ (levelCombination (E.upper.leviLevel PL) d b) z') : z = z' := by
  let t := ((D) m).2
  obtain ⟨u⟩ := nonempty_fieldOrbit (isRegularSemisimple_generalLinear_one (scalarGeneralLinearEquiv F t))
    E.extension E.cyclic
  let β := scalarReferenceMeasure t u
  obtain ⟨hβ, hβ'⟩ := scalarReferenceMeasure_haar t u
  obtain ⟨q, hq, hscale⟩ := E.exists_leadingReference_scale hE w B P hP m hm β
    (E.multiplierReferenceEquiv hE w B P hP hB m hi hm) ρ hρ
  have hx := E.regular_leadingReferenceBlocks hE w B P hP m hm
  let ε := E.leadingFunctional hE w B (leadingRank B) (leadingRank_spec B) ((D) m).1 hx (l)
  have hf := E.ordinaryMultiplier_sum hE w B (leadingRank B) (leadingRank_spec B) P hP hB m hm hi
    hx (l) β hscale c a hz
  have hrep := (E.scalarNormFibre_single t).representatives
  have hg := E.twistedMultiplier_sum hE w B (leadingRank B) (leadingRank_spec B) P hP hPL hB m hm hi
    hx (l) β hscale hrep d b hz'
  have he := E.matchesMultiplierSums_of_levi (E.extension.cycle E.cyclic) hE w B (leadingRank B)
    (leadingRank_spec B) P hP hPL hB hi ε c a d b h
  exact smul_right_injective ℂ (show (q : ℝ) ≠ 0 from ne_of_gt hq) (he t u _ _ hf hg)

end UnramifiedSimilitudeDatum

/-- The factorwise matching identities imply regular matching for the Levi norm pair. -/
theorem similitudeRegularLeviProductMatching
    {F : Type} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
    (E : UnramifiedSimilitudeDatum.{0, 0, 0, 0, 0, 0} F n) :
    SimilitudeRegularLeviProductMatching E := by
  intro hE _hGL hsmall P m hm hproper _hminimal
  dsimp only
  intro f φ hp a o rF rL oF oL eF eL heF heL hf hφ
  have hz := E.ordinaryLeviSum_of_ambient P m hm a o rF oF eF heF f hf
  have hz' := E.twistedLeviSum_of_ambient P m hm a o rL oL eL heL φ hφ
  obtain ⟨w, -, hw⟩ := E.base.exists_fixedIndex_of_isField hE
  let B := P.blocks w
  have hP : ∀ j, P.blocks j = B := fun j => congrArg P.blocks (hw j)
  have hPL := E.upperLeviShape_blocks_of_field hE P w
  have hB := E.base.reverse_blocks_of_field hE P w
  obtain ⟨s, g, c, eg⟩ := E.base.leviLevel_expansion P f hp.1
  obtain ⟨s', g', c', eg'⟩ := E.upper.leviLevel_expansion (E.upperLeviShape P) φ hp.2.1
  subst f φ
  cases isEmpty_or_nonempty (SimilitudeModel.MiddleBlock B) with
  | inl hi =>
    exact E.leviSum_eq_multiplier hE w B P hP hPL hB m hm hi
      a.reference a.referenceHaar c g c' g' hp hz hz'
  | inr hi =>
    obtain ⟨i⟩ := hi
    let : NeZero (B.size i.val) := ⟨(B.positive i.val).ne'⟩
    exact E.leviSum_eq_middle_of_smaller hE w B P hP hPL hB m hm i hproper hsmall
      a.reference a.referenceHaar c g c' g' hp hz hz'

end Langlands.BaseChange.Unitary
