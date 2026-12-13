import Langlands.BaseChange.Unitary.SimilitudeLeviMiddleSum

/-! # Comparison of projected orbital sums by regular stable matching -/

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

open Langlands.Shimura.KottwitzLocal (ConjugacyRepresentatives)
attribute [local instance] LocalFieldTopology.generalLinear_locallyCompactSpace

/-- The part of stable matching needed after projecting a Levi sum. -/
def MatchesProjectedSums (f : E.base.G → ℂ) (φ : E.upper.G → ℂ) : Prop :=
  ∀ (γ : E.base.G) (hγ : E.base.IsRegularSemisimple γ),
    Nonempty (ConjugacyRepresentatives E.action.toMonoidHom {y | E.IsNormOf γ y}) ∧
    ∀ (β : Measure (E.base.centralizer γ)), β.IsHaarMeasure →
      ∀ z z' : ℂ, E.HasOrdinarySum hγ β f z → E.HasTwistedSum hγ β φ z' → z = z'

theorem matchesProjectedSums_of_regularStableMatching {f : SchwartzBruhat E.base.G}
    {φ : SchwartzBruhat E.upper.G} (h : RegularStableMatching E f φ) :
    E.MatchesProjectedSums f φ := by
  intro γ hγ
  obtain ⟨_, hrep, hmatch⟩ := h γ hγ
  refine ⟨hrep, ?_⟩
  rintro β hβ z z' ⟨rF, hF⟩ ⟨rL, hL⟩
  let a : SimilitudeRegularFibreChoices E γ :=
    { ordinary := rF
      twisted := rL
      reference := β
      referenceHaar := hβ
      ordinaryFrame y := ⟨y.property.2.choose, y.property.2.choose_spec⟩
      twistedFrame y := ⟨y.property.2.choose, y.property.2.choose_spec⟩ }
  obtain ⟨⟨oF, oL, ho⟩, he⟩ := hmatch rF rL β hβ a.ordinaryFrame a.twistedFrame
  let o : SimilitudeRegularFibreMeasures E γ hγ a :=
    ⟨oF, oL, ho.1, ho.2⟩
  exact (hF oF (E.ordinaryTransported_fibre hγ o)).symm.trans
    ((he oF oL ho).2.2.trans (hL oL (E.twistedTransported_fibre hγ o)))

local notation "PL" => E.upperLeviShape P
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

include hr hPL hx in
/-- A norm pair on the Levi gives equal sums when the middle group satisfies
regular stable matching for norm pairs, with a common product reference scale. -/
theorem leviSum_eq_of_middle (hρ : ρ = q • productReference (R) (α) β) (hq : 0 < q)
    (hβ : β.IsHaarMeasure) (hX : (J).base.IsRegularSemisimple (X))
    (hmatch : ∀ (f : SchwartzBruhat (J).base.G) (φ : SchwartzBruhat (J).upper.G),
      IsNormPair (J) f φ → RegularStableMatching (J) f φ)
    {I' : Type*} [Fintype I'] (c : I → ℂ) (a : I → E.base.standardLevi P)
    (d : I' → ℂ) (b : I' → E.upper.standardLevi PL)
    (h : IsLeviNormPair E P (levelCombination (E.base.leviLevel P) c a)
      (levelCombination (E.upper.leviLevel PL) d b))
    {z z' : ℂ} (hz : E.OrdinaryLeviSum P m hm ρ (levelCombination (E.base.leviLevel P) c a) z)
    (hz' : E.TwistedLeviSum P m hm ρ (levelCombination (E.upper.leviLevel PL) d b) z') : z = z' := by
  have hp := E.isNormPair_middleTests hE w B r hr P hP hPL hB i (ε) c a d b h
  obtain ⟨hrep, he⟩ := (J).matchesProjectedSums_of_regularStableMatching (hmatch _ _ hp) (X) hX
  have hf := E.ordinaryMiddle_sum hE w B r hr P hP hB m hm i hx l β hρ hX c a hz
  have hg := E.twistedMiddle_sum hE w B r hr P hP hPL hB m hm i hx l β hρ hX hrep d b hz'
  exact smul_right_injective ℂ (show (q : ℝ) ≠ 0 from ne_of_gt hq) (he β hβ _ _ hf hg)

end UnramifiedSimilitudeDatum
end Langlands.BaseChange.Unitary
