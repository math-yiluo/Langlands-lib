import Langlands.BaseChange.Unitary.SimilitudeLeviMiddleTransport
import Langlands.BaseChange.Unitary.SimilitudeLeviTransportedMeasure
import Langlands.BaseChange.Unitary.SimilitudeLeviSliceEvaluation
import Langlands.BaseChange.Unitary.SimilitudeLeviMiddleNormPair

/-! # The two orbital slices with a middle similitude group -/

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

namespace SimilitudeModel

/-- The product Haar of the leading blocks with volume one at the linear levels. -/
def leadingLevelHaar {S : Type*} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S]
    [T2Space S] {n : ℕ} (C : SimilitudeModel S n) (B : BlockShape n) :
    Measure (∀ j : LeadingBlock B, GeneralLinear (B.size j.val) C.M) :=
  Measure.pi fun j => Measure.haarMeasure (levelPositiveCompacts (C.linearBlockLevel (B.size j.val)))

end SimilitudeModel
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

variable (i : MiddleBlock B) [NeZero (B.size i.val)]
local notation "D" => E.base.leviProductEquivMiddle B P hP hB i
local notation "U" => E.upper.leviProductEquivMiddle B PL hPL hB i
local notation "R" => E.middleReferenceEquiv hE w B P hP hB m i hm
local notation "J" => E.antidiagonalRank (B.size i.val)
local notation "x" => ((D) m).1
local notation "X" => ((D) m).2

variable (hx : ∀ j : LeadingBlock B, IsRegularSemisimple (E.linearBlockBaseEquiv hE w (B.size j.val) (((E.base.leviProductEquivMiddle B P hP hB i) m).1 j)))
  (l : ∀ j : LeadingBlock B, FieldOrbit (E.linearBlockBaseEquiv hE w (B.size j.val) (((E.base.leviProductEquivMiddle B P hP hB i) m).1 j)))
  {q : ℝ≥0} {ρ : Measure (E.base.centralizer m.val)}
  (β : Measure ((E.antidiagonalRank (B.size i.val)).base.centralizer ((E.base.leviProductEquivMiddle B P hP hB i) m).2)) [SigmaFinite β]
  {I : Type*} [Fintype I]

local notation "ε" => E.leadingFunctional hE w B r hr (x) hx l
local notation "α" => E.leadingReferenceMeasure hE w B (x) l

/-- The ordinary slice is exactly the base middle test. -/
theorem ordinaryMiddle_slice (hρ : ρ = q • productReference (R) (α) β)
    {y : E.base.standardLevi P} (hy : E.base.IsLeviStablyConjugate P m y)
    {κ : Measure (E.base.standardLevi P)} (ho : E.OrdinaryTransported hm ρ y.val (κ.map Subtype.val))
    {ν : Measure (J).base.G} {hX : (J).base.IsRegularSemisimple (X)}
    (hn : (J).OrdinaryTransported hX β ((D) y).2 ν)
    (c : I → ℂ) (a : I → E.base.standardLevi P) :
    OrbitalSliceEvaluation (D) (MonoidHom.id _) (E.base.leadingLevelHaar B) y q κ ν
      (levelCombination (E.base.leviLevel P) c a) (E.baseMiddleTest hE w B r hr P hP hB i (ε) c a) := by
  obtain ⟨z, hz⟩ := E.exists_ordinaryBlockFrame B P hP m y hy
  obtain ⟨g, hg, hs, ho⟩ := ho
  obtain ⟨k, hk, ht, hn⟩ := hn
  have ha := E.evaluates_baseLeading hE w B r hr (x) hx l (fun j => (z j.val)⁻¹) ((D) y).1
    (fun j => by rw [inv_inv]; exact (hz j.val).symm)
  have hb : BorelSpace (J).base.G := (J).base.borelSpace
  have htG : IsTopologicalGroup (J).base.G := inferInstance
  have he := orbitalSliceEvaluation_of_reference (H := ∀ j : LeadingBlock B, GeneralLinear (B.size j.val) E.base.M)
    («J» := (J).base.G) (G := E.base.standardLevi P) (I := I) (B := ↥((J).base.centralizer (X)))
    (A := E.LeadingReference hE w B (x)) («R» := ↥(E.base.centralizer m.val)) (M := E.base.G)
    (ι := Subtype.val) (ρ := ρ) (ν := ν) (κ := κ) (q := q) (β := β)
  exact he (D) (MonoidHom.id _) (E.base.leadingLevelHaar B) y
    (R) (α) (MeasurableEmbedding.subtype_coe (E.base.isClosed_standardLevi P).measurableSet)
    hρ (E.continuous_leadingBaseMap hE w B (x) (fun j => (z j.val)⁻¹)).measurable
    (continuous_subtype_val.comp ((J).base.centralizerConj hX k hk ht).continuous).measurable
    (continuous_subtype_val.comp (E.base.centralizerConj hm g hg hs).continuous).measurable
    (E.ordinaryMiddle_transport hE w B P hP hB m hm i g hg hs z hz hX k hk ht) ho hn ha
    (E.base.leviLevel P) (J).base.K (E.base.levelDoubleCoset_productMiddle B P hP hB O hO i) c a

/-- The twisted slice is the middle test with transferred leading coefficients. -/
theorem twistedMiddle_slice (hρ : ρ = q • productReference (R) (α) β)
    {y : E.upper.standardLevi PL} (hy : E.IsLeviNormOf P m y)
    {κ : Measure (E.upper.standardLevi PL)} (ho : E.TwistedTransported hm ρ y.val (κ.map Subtype.val))
    {ν : Measure (J).upper.G} {hX : (J).base.IsRegularSemisimple (X)}
    (hn : (J).TwistedTransported hX β ((U) y).2 ν)
    (c : I → ℂ) (a : I → E.upper.standardLevi PL) :
    OrbitalSliceEvaluation (U) (E.leadingTwist B) (E.upper.leadingLevelHaar B) y q κ ν
      (levelCombination (E.upper.leviLevel PL) c a) (E.upperMiddleTest hE w B r hr P hPL hB i (ε) c a) := by
  obtain ⟨z, hz⟩ := E.exists_normBlockFrame B P hP hPL m y hy
  obtain ⟨g, hg, hs, ho⟩ := ho
  obtain ⟨k, hk, ht, hn⟩ := hn
  have ha := E.evaluates_upperLeading hE w B r hr (x) hx l (fun j => z j.val) ((U) y).1
    (fun j => by
      rw [E.upper.leviProductEquivMiddle_leading, ← hz j.val, MulAut.conj_apply]
      simp only [inv_mul_cancel_left, mul_assoc, inv_mul_cancel, mul_one, E.base.leviProductEquivMiddle_leading])
  have hb : BorelSpace (J).upper.G := (J).upper.borelSpace
  have htG : IsTopologicalGroup (J).upper.G := inferInstance
  have he := orbitalSliceEvaluation_of_reference (H := ∀ j : LeadingBlock B, GeneralLinear (B.size j.val) E.upper.M)
    («J» := (J).upper.G) (G := E.upper.standardLevi PL) (I := I) (B := ↥((J).base.centralizer (X)))
    (A := E.LeadingReference hE w B (x)) («R» := ↥(E.base.centralizer m.val)) (M := E.upper.G)
    (ι := Subtype.val) (ρ := ρ) (ν := ν) (κ := κ) (q := q) (β := β)
  exact he (U) (E.leadingTwist B) (E.upper.leadingLevelHaar B) y
    (R) (α) (MeasurableEmbedding.subtype_coe (E.upper.isClosed_standardLevi PL).measurableSet)
    hρ (E.continuous_leadingUpperMap hE w B (x) (fun j => z j.val)).measurable
    (continuous_subtype_val.comp ((J).twistedCentralizerConj hX k hk ht).continuous).measurable
    (continuous_subtype_val.comp (E.twistedCentralizerConj hm g hg hs).continuous).measurable
    (E.twistedMiddle_transport hE w B P hP hPL hB m hm i g hg hs z hz hX k hk ht) ho hn ha
    (E.upper.leviLevel PL) (J).upper.K (E.upper.levelDoubleCoset_productMiddle B PL hPL hB OL hOL i) c a

end UnramifiedSimilitudeDatum
end Langlands.BaseChange.Unitary
