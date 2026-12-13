import Langlands.BaseChange.Unitary.SimilitudeLeviMiddleSlice
import Langlands.BaseChange.Unitary.SimilitudeLeviOrbitSum

/-! # Projection of the Levi sums to the middle similitude group -/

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

/-- A stable sum obtained with the ordinary reference normalization. -/
abbrev HasOrdinarySum {γ : E.base.G} (hγ : E.base.IsRegularSemisimple γ)
    (μ : Measure (E.base.centralizer γ)) (f : E.base.G → ℂ) (z : ℂ) : Prop :=
  HasOrbitalSum (MonoidHom.id _) E.base.normalizedHaar {y | E.base.IsStablyConjugate γ y}
    (E.OrdinaryTransported hγ μ) f z

/-- A twisted sum obtained with the norm reference normalization. -/
abbrev HasTwistedSum {γ : E.base.G} (hγ : E.base.IsRegularSemisimple γ)
    (μ : Measure (E.base.centralizer γ)) (f : E.upper.G → ℂ) (z : ℂ) : Prop :=
  HasOrbitalSum E.action.toMonoidHom E.upper.normalizedHaar {y | E.IsNormOf γ y}
    (E.TwistedTransported hγ μ) f z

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

/-- The ordinary Levi sum projects to the stable sum of the base middle test. -/
theorem ordinaryMiddle_sum (hρ : ρ = q • productReference (R) (α) β)
    (hX : (J).base.IsRegularSemisimple (X)) (c : I → ℂ) (a : I → E.base.standardLevi P)
    {z : ℂ} (hz : E.OrdinaryLeviSum P m hm ρ (levelCombination (E.base.leviLevel P) c a) z) :
    (J).HasOrdinarySum hX β (E.baseMiddleTest hE w B r hr P hP hB i (ε) c a) ((q : ℝ) • z) := by
  let (k : ℕ) : LocallyCompactSpace (GeneralLinear k E.base.M) :=
    (E.linearBlockBaseEquiv hE w k).toHomeomorph.isClosedEmbedding.locallyCompactSpace
  let : LocallyCompactSpace (E.base.standardLevi P) := (E.base.isClosed_standardLevi P).locallyCompactSpace
  have : (E.base.leadingLevelHaar B).IsHaarMeasure := by unfold leadingLevelHaar; infer_instance
  have : (J).base.normalizedHaar.IsHaarMeasure := by unfold normalizedHaar; infer_instance
  refine RealizesOrbitalSum.project (H := ∀ j : LeadingBlock B, GeneralLinear (B.size j.val) E.base.M)
    («J» := (J).base.G) hz (MonoidHom.id _) (J).base.normalizedHaar _ ((J).OrdinaryTransported hX β)
    _ q (D) (MonoidHom.id _) (E.base.leadingLevelHaar B) (E.ordinaryMiddleFibre B P hP hB m i)
    continuous_id (E.base.leviHaar_eq_map_productMiddle B P hP hB O hO i) ?_
  intro y hy κ ho ν hn
  exact E.ordinaryMiddle_slice hE w B r hr P hP hB m hm i hx l β hρ hy ho hn c a

/-- In the absence of a leading norm, every upper middle coefficient vanishes. -/
theorem upperMiddleTest_zero (h : ¬ (E.leadingNormFibre B (x)).Nonempty)
    (c : I → ℂ) (a : I → E.upper.standardLevi PL) (t : (J).upper.G) :
    E.upperMiddleTest hE w B r hr P hPL hB i (ε) c a t = 0 := by
  unfold upperMiddleTest
  rw [levelCombination_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [E.leadingFunctional_prod_eq_zero hE w B r hr (x) hx l h ((U) (a j)).1, mul_zero, zero_mul]

/-- The twisted projection also holds for an empty leading norm fibre,
provided that the smaller norm fibre admits representatives. -/
theorem twistedMiddle_sum (hρ : ρ = q • productReference (R) (α) β)
    (hX : (J).base.IsRegularSemisimple (X))
    (hrep : Nonempty (ConjugacyRepresentatives (J).action.toMonoidHom {y | (J).IsNormOf (X) y}))
    (c : I → ℂ) (a : I → E.upper.standardLevi PL)
    {z : ℂ} (hz : E.TwistedLeviSum P m hm ρ (levelCombination (E.upper.leviLevel PL) c a) z) :
    (J).HasTwistedSum hX β (E.upperMiddleTest hE w B r hr P hPL hB i (ε) c a) ((q : ℝ) • z) := by
  by_cases h : (E.leadingNormFibre B (x)).Nonempty
  · let (k : ℕ) : LocallyCompactSpace (GeneralLinear k E.upper.M) :=
      (E.coefficientCoordinates hE w).linear_locallyCompactSpace k
    let : LocallyCompactSpace (E.upper.standardLevi PL) := (E.upper.isClosed_standardLevi PL).locallyCompactSpace
    have : (E.upper.leadingLevelHaar B).IsHaarMeasure := by unfold leadingLevelHaar; infer_instance
    have : (J).upper.normalizedHaar.IsHaarMeasure := by unfold normalizedHaar; infer_instance
    refine RealizesOrbitalSum.project (H := ∀ j : LeadingBlock B, GeneralLinear (B.size j.val) E.upper.M)
      («J» := (J).upper.G) hz (J).action.toMonoidHom (J).upper.normalizedHaar _ ((J).TwistedTransported hX β)
      _ q (U) (E.leadingTwist B) (E.upper.leadingLevelHaar B) (E.twistedMiddleFibre hE w B P hP hPL hB m i h)
      (E.continuous_leviAction P) (E.upper.leviHaar_eq_map_productMiddle B PL hPL hB OL hOL i) ?_
    intro y hy κ ho ν hn
    exact E.twistedMiddle_slice hE w B r hr P hP hPL hB m hm i hx l β hρ hy ho hn c a
  · refine RealizesOrbitalSum.empty hz _ _ _ _ _ q hrep ?_
      (E.upperMiddleTest_zero hE w B r hr P hP hPL hB m i hx l h c a)
    rintro ⟨y, hy⟩
    exact h ⟨((U) y).1, ((E.isLeviNormOf_iff_productMiddle B P hP hPL hB m y i).mp hy).1⟩

end UnramifiedSimilitudeDatum
end Langlands.BaseChange.Unitary
