import Langlands.BaseChange.Unitary.SimilitudeLeviMiddleMatching

/-! # Leading field orbits and the scale of a product reference -/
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

/-- The leading block tuple of the reference element, common to the two product descriptions. -/
abbrev leadingReferenceBlocks : ∀ j : LeadingBlock B, GeneralLinear (B.size j.val) E.base.M :=
  fun j => E.base.leviBlocks B P hP m j.val

local notation "x" => E.leadingReferenceBlocks B P hP m
local notation "e" => fun j : LeadingBlock B => E.linearBlockBaseEquiv hE w (B.size j.val)

omit [NeZero n] in
include hm in
theorem regular_leadingReferenceBlocks (j : LeadingBlock B) :
    IsRegularSemisimple ((e) j ((x) j)) :=
  E.base.separable_charpoly_leviBlock B P hP hm j.val w

/-- For each leading block fix a field centralizer measure and a compatible quotient. -/
def leadingFieldOrbits (h : E.base.IsRegularSemisimple m.val) (j : LeadingBlock B) :
    FieldOrbit ((e) j ((x) j)) :=
  (nonempty_fieldOrbit (E.regular_leadingReferenceBlocks hE w B P hP m h j)
    (E.coefficientCoordinates hE w) (E.coefficientGenerator_cyclic hE w)).some

local notation "l" => E.leadingFieldOrbits hE w B P hP m hm
local notation "α" => E.leadingReferenceMeasure hE w B (x) (l)

/-- The Hecke algebra rank parameter is one less than the size of the block. -/
def leadingRank (j : LeadingBlock B) := B.size j.val - 1

omit [NeZero n] in
theorem leadingRank_spec (j : LeadingBlock B) : B.size j.val = leadingRank B j + 1 :=
  (Nat.sub_add_cancel (B.positive j.val)).symm

/-- The same positive scalar works for all orbits once the final factor
of the reference measure has been fixed. -/
theorem exists_leadingReference_scale {T : Type} [Group T] [TopologicalSpace T] [IsTopologicalGroup T]
    [MeasurableSpace T] [BorelSpace T] [SecondCountableTopology T]
    (β : Measure T) [SigmaFinite β] [β.IsHaarMeasure] [β.IsMulRightInvariant]
    (d : E.LeadingReference hE w B (x) × T ≃ₜ* E.base.centralizer m.val)
    (ρ : Measure (E.base.centralizer m.val)) (hρ : ρ.IsHaarMeasure) :
    ∃ q : ℝ≥0, 0 < q ∧ ρ = q • productReference d (α) β := by
  let : LocallyCompactSpace (E.base.centralizer m.val) :=
    (E.base.isClosed_centralizer m.val).locallyCompactSpace
  have : ρ.IsMulRightInvariant :=
    isMulRightInvariant_of_forall_mul_comm ρ (E.base.centralizer_mul_comm hm)
  obtain ⟨ha, ha'⟩ := E.leadingReferenceMeasure_haar hE w B (x) (l)
  exact exists_productReference_scale d (α) β ρ

variable (i : MiddleBlock B) [NeZero (B.size i.val)]
local notation "D" => E.base.leviProductEquivMiddle B P hP hB i
local notation "J" => E.antidiagonalRank (B.size i.val)
local notation "X" => ((D) m).2
local notation "PL" => E.upperLeviShape P

include hE w hP hPL hB i in
/-- For a middle block, the smaller-rank hypothesis gives Levi matching
with any ambient reference Haar measure. -/
theorem leviSum_eq_middle_of_smaller (hproper : E.base.standardLevi P ≠ ⊤)
    (hsmall : ∀ (k : ℕ) [NeZero k], k < n →
      ∀ (A : UnramifiedSimilitudeDatum.{0, 0, 0, 0, 0, 0} F k), IsField A.base.M →
        ∀ (f : SchwartzBruhat A.base.G) (φ : SchwartzBruhat A.upper.G),
          IsNormPair A f φ → RegularStableMatching A f φ)
    (ρ : Measure (E.base.centralizer m.val)) (hρ : ρ.IsHaarMeasure)
    {I I' : Type*} [Fintype I] [Fintype I'] (c : I → ℂ) (a : I → E.base.standardLevi P)
    (d : I' → ℂ) (b : I' → E.upper.standardLevi PL)
    (h : IsLeviNormPair E P (levelCombination (E.base.leviLevel P) c a)
      (levelCombination (E.upper.leviLevel PL) d b))
    {z z' : ℂ} (hz : E.OrdinaryLeviSum P m hm ρ (levelCombination (E.base.leviLevel P) c a) z)
    (hz' : E.TwistedLeviSum P m hm ρ (levelCombination (E.upper.leviLevel PL) d b) z') : z = z' := by
  have hX : (J).base.IsRegularSemisimple (X) :=
    E.base.isRegularSemisimple_leviMiddleProjection B P hP hB hm i
  let : LocallyCompactSpace ((J).base.centralizer (X)) :=
    ((J).base.isClosed_centralizer (X)).locallyCompactSpace
  let β : Measure ((J).base.centralizer (X)) := Measure.haar
  have hβ : β.IsHaarMeasure := by unfold β; infer_instance
  have : β.IsMulRightInvariant :=
    isMulRightInvariant_of_forall_mul_comm β ((J).base.centralizer_mul_comm hX)
  obtain ⟨q, hq, hscale⟩ := E.exists_leadingReference_scale hE w B P hP m hm β
    (E.middleReferenceEquiv hE w B P hP hB m i hm) ρ hρ
  have hlt := E.base.size_lt_of_standardLevi_ne_top B P hP hproper i.val
  exact E.leviSum_eq_of_middle hE w B (leadingRank B) (leadingRank_spec B) P hP hPL hB m hm i
    (E.regular_leadingReferenceBlocks hE w B P hP m hm) (l) β hscale hq hβ hX
    (hsmall _ hlt (J) hE) c a d b h hz hz'

end UnramifiedSimilitudeDatum
end Langlands.BaseChange.Unitary
