import Langlands.BaseChange.Unitary.SimilitudeLeviMultiplierSlice
import Langlands.BaseChange.Unitary.SimilitudeLeviOrbitSum

/-! # Projection of the Levi sums to the multiplier -/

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

open Langlands.Shimura.KottwitzLocal (ConjugacyRepresentatives)
attribute [local instance] LocalFieldTopology.generalLinear_locallyCompactSpace

local notation "μ₀" => Measure.haarMeasure (levelPositiveCompacts (L₀))
local notation "μ₁" => Measure.haarMeasure (levelPositiveCompacts (L₁))
local notation "τ" => Units.map E.generator.toRingHom.toMonoidHom

/-- The orbital sum at a fixed base multiplier with centralizer measure `β`. -/
abbrev HasBaseMultiplierSum (t : Fˣ) (β : Measure Fˣ) (f : Fˣ → ℂ) (z : ℂ) : Prop :=
  HasOrbitalSum (MonoidHom.id _) (μ₀) {y | t = y} (fun _ ν => ν = β) f z

/-- The sum over the scalar norm fibre with reference measure extended from the base. -/
abbrev HasUpperMultiplierSum (t : Fˣ) (β : Measure Fˣ) (f : E.extension.Lˣ → ℂ) (z : ℂ) : Prop :=
  HasOrbitalSum (τ) (μ₁) {y | t = E.scalarNorm y} (fun _ ν => ν = β.map (v)) f z

variable (hx : ∀ j : LeadingBlock B, IsRegularSemisimple (E.linearBlockBaseEquiv hE w (B.size j.val) (((E.base.leviProductEquivMultiplier B P hP hB hi) m).1 j)))
  (l : ∀ j : LeadingBlock B, FieldOrbit (E.linearBlockBaseEquiv hE w (B.size j.val) (((E.base.leviProductEquivMultiplier B P hP hB hi) m).1 j)))
  {q : ℝ≥0} {ρ : Measure (E.base.centralizer m.val)}
  (β : Measure Fˣ) [SigmaFinite β]

local notation "ε" => E.leadingFunctional hE w B r hr (x) hx l
local notation "α" => E.leadingReferenceMeasure hE w B (x) l
/-- The ordinary Levi sum projects to the base multiplier test. -/
theorem ordinaryMultiplier_sum (hρ : ρ = q • productReference (R) (α) β)
    (c : I → ℂ) (a : I → E.base.standardLevi P)
    {z : ℂ} (hz : E.OrdinaryLeviSum P m hm ρ (levelCombination (E.base.leviLevel P) c a) z) :
    HasBaseMultiplierSum ((D) m).2 β (E.baseMultiplierTest hE w B r hr P hP hB hi (ε) c a) ((q : ℝ) • z) := by
  let (k : ℕ) : LocallyCompactSpace (GeneralLinear k E.base.M) :=
    (E.linearBlockBaseEquiv hE w k).toHomeomorph.isClosedEmbedding.locallyCompactSpace
  let : LocallyCompactSpace (E.base.standardLevi P) := (E.base.isClosed_standardLevi P).locallyCompactSpace
  have : (E.base.leadingLevelHaar B).IsHaarMeasure := by unfold leadingLevelHaar; infer_instance
  refine RealizesOrbitalSum.project (H := ∀ j : LeadingBlock B, GeneralLinear (B.size j.val) E.base.M)
    (J := Fˣ) hz (MonoidHom.id _) (μ₀) _ (fun _ ν => ν = β)
    _ q (D) (MonoidHom.id _) (E.base.leadingLevelHaar B) (E.ordinaryMultiplierFibre B P hP hB m hi)
    continuous_id (E.base.leviHaar_eq_map_productMultiplier B P hP hB O hO hop hc hi) ?_
  intro y hy κ ho ν hn
  subst ν
  exact E.ordinaryMultiplier_slice hE w B r hr P hP hB m hm hi hx l β hρ hy ho c a

omit [NeZero n] in
/-- In the absence of a leading norm, every upper multiplier coefficient vanishes. -/
theorem upperMultiplierTest_zero (h : ¬ (E.leadingNormFibre B (x)).Nonempty)
    (c : I → ℂ) (a : I → E.upper.standardLevi PL) (t : E.extension.Lˣ) :
    E.upperMultiplierTest hE w B r hr P hPL hB hi (ε) c a t = 0 := by
  unfold upperMultiplierTest
  rw [levelCombination_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  unfold upperMultiplierWeights
  rw [E.leadingFunctional_prod_eq_zero hE w B r hr (x) hx l h ((U) (a j)).1, mul_zero, zero_mul]

/-- The twisted projection to the scalar norm fibre, including an empty leading fibre. -/
theorem twistedMultiplier_sum (hρ : ρ = q • productReference (R) (α) β)
    (hrep : Nonempty (ConjugacyRepresentatives (τ) {y | ((D) m).2 = E.scalarNorm y}))
    (c : I → ℂ) (a : I → E.upper.standardLevi PL)
    {z : ℂ} (hz : E.TwistedLeviSum P m hm ρ (levelCombination (E.upper.leviLevel PL) c a) z) :
    E.HasUpperMultiplierSum ((D) m).2 β (E.upperMultiplierTest hE w B r hr P hPL hB hi (ε) c a) ((q : ℝ) • z) := by
  by_cases h : (E.leadingNormFibre B (x)).Nonempty
  · let (k : ℕ) : LocallyCompactSpace (GeneralLinear k E.upper.M) :=
      (E.coefficientCoordinates hE w).linear_locallyCompactSpace k
    let : LocallyCompactSpace (E.upper.standardLevi PL) := (E.upper.isClosed_standardLevi PL).locallyCompactSpace
    have : (E.upper.leadingLevelHaar B).IsHaarMeasure := by unfold leadingLevelHaar; infer_instance
    refine RealizesOrbitalSum.project (H := ∀ j : LeadingBlock B, GeneralLinear (B.size j.val) E.upper.M)
      (J := E.extension.Lˣ) hz (τ) (μ₁) _ (fun _ ν => ν = β.map (v))
      _ q (U) (E.leadingTwist B) (E.upper.leadingLevelHaar B) (E.twistedMultiplierFibre hE w B P hP hPL hB m hi h)
      (E.continuous_leviAction P) (E.upper.leviHaar_eq_map_productMultiplier B PL hPL hB OL hOL hoL hcL hi) ?_
    intro y hy κ ho ν hn
    subst ν
    exact E.twistedMultiplier_slice hE w B r hr P hP hPL hB m hm hi hx l β hρ hy ho c a
  · refine RealizesOrbitalSum.empty hz _ _ _ _ _ q hrep ?_
      (E.upperMultiplierTest_zero hE w B r hr P hP hPL hB m hi hx l h c a)
    rintro ⟨y, hy⟩
    exact h ⟨((U) y).1, ((E.isLeviNormOf_iff_productMultiplier B P hP hPL hB m y hi).mp hy).1⟩

end UnramifiedSimilitudeDatum
end Langlands.BaseChange.Unitary
