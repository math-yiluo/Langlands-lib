import Langlands.BaseChange.Unitary.SimilitudeLeviScalarOrbit

/-! # Equality of projected multiplier sums -/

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

attribute [local instance high] generalLinearBorel SimilitudeModel.borelMeasurableSpace leftQuotientMeasurableSpace
attribute [local instance] generalLinear_borelSpace SimilitudeModel.borelSpace leftQuotient_borelSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
  SimilitudeModel.linearSecondCountable

private local instance subgroupBorelSpace {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] (H : Subgroup G) : BorelSpace H := Subtype.borelSpace _

private local instance {G : Type*} [Group G] [TopologicalSpace G] [SecondCountableTopology G]
    (H : Subgroup G) : SecondCountableTopology H :=
  TopologicalSpace.Subtype.secondCountableTopology _

section Single
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] {θ : G →* G} {X : Set G} {μ κ : Measure G}
  {I : Type*} [Fintype I] (L : CompactOpenLevel G) (c : I → ℂ) (a : I → G) {z : ℂ}

/-- On a fibre containing at most one class, common orbital evaluations on
individual double cosets determine the sum on any finite combination. -/
theorem AtMostOneTwistedClass.eq_sum (h : AtMostOneTwistedClass θ X)
    (hz : HasOrbitalSum θ μ X (fun _ ν => ν = κ) (levelCombination L c a) z)
    (v : G → ℂ) (he : ¬ X.Nonempty → ∀ g, v g = 0)
    (hv : ∀ y ∈ X, OrbitalMeasuresAt.Evaluates θ μ y κ (fun g t => levelDoubleCoset L g t) v) :
    z = ∑ i, c i * v (a i) := by
  refine h.eq_value hz _ (fun hx => Finset.sum_eq_zero fun i _ => by rw [he hx, mul_zero]) ?_
  intro y
  obtain ⟨m, hm, hval⟩ := hv _ y.property
  refine ⟨m, hm, ?_⟩
  have hf (u : LeftQuotient (twistedCentralizer θ y.val)) :
      twistedOrbitFunction θ y.val (levelCombination L c a) u =
        ∑ i, c i * twistedOrbitFunction θ y.val (levelDoubleCoset L (a i)) u := by
    induction u using Quotient.inductionOn with
    | h g => exact levelCombination_apply L c a _
  unfold twistedOrbitalIntegral
  rw [funext hf, integral_finsetSum _ (fun i _ => ((hval (a i)).1.const_mul (c i)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul]
  exact congrArg (c i * ·) (hval (a i)).2

end Single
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
variable (t : Fˣ) (m : FieldOrbit (scalarGeneralLinearEquiv F t))
local notation "η" => sphericalOrbital («K» := F) (k := 1) (r := 0)
  (isRegularSemisimple_generalLinear_one ((e₀) t)) m rfl

variable {I I' : Type*} [Fintype I] [Fintype I'] {z z' : ℂ}

/-- The base and twisted sums agree for all evaluations with measure
induced by the same rank-one field orbit. -/
def MatchesMultiplierSums (f : Fˣ → ℂ) (φ : E.extension.Lˣ → ℂ) : Prop :=
  ∀ (s : Fˣ) (b : FieldOrbit (scalarGeneralLinearEquiv F s)) (u u' : ℂ),
    HasBaseMultiplierSum s (scalarReferenceMeasure s b) f u →
    E.HasUpperMultiplierSum s (scalarReferenceMeasure s b) φ u' → u = u'

theorem eq_baseMultiplierSum (c : I → ℂ) (a : I → Fˣ)
    (hz : HasBaseMultiplierSum t (scalarReferenceMeasure t m) (levelCombination (L₀) c a) z) :
    z = (η) (∑ i, c i • scalarSphericalTest K (a i)) := by
  have h : AtMostOneTwistedClass (MonoidHom.id Fˣ) {y | t = y} := by
    intro y hy s hs
    refine ⟨1, trivial, ?_⟩
    change (1 : Fˣ)⁻¹ * y * (MonoidHom.id _) 1 = s
    simpa using (show t = y from hy).symm.trans (show t = s from hs)
  simp only [map_sum, map_smul, smul_eq_mul]
  refine h.eq_sum (L₀) c a hz (fun g => (η) (scalarSphericalTest K g))
    (fun he => (he ⟨t, rfl⟩).elim) ?_
  intro y hy
  rw [← show t = y from hy]
  exact evaluates_baseMultiplier t m

variable [NeZero n] (A : E.extension.Cycle E.generator E.degree)

theorem eq_upperMultiplierSum (c : I → ℂ) (a : I → E.extension.Lˣ)
    (hz : E.HasUpperMultiplierSum t (scalarReferenceMeasure t m) (levelCombination (L₁) c a) z) :
    z = (η) (∑ i, c i • E.transferredMultiplierTest A (a i)) := by
  simp only [map_sum, map_smul, smul_eq_mul]
  exact (E.scalarNormFibre_single t).eq_sum (L₁) c a hz
    (fun g => (η) (E.transferredMultiplierTest A g)) (E.scalarOrbital_transferred_eq_zero t m A)
    (fun _ hy => E.evaluates_upperMultiplier t m A hy)

variable (hE : IsField E.base.M) (w : E.base.unitary.W)
  (B : BlockShape n) (r : LeadingBlock B → ℕ) (hr : ∀ j : LeadingBlock B, B.size j.val = r j + 1)
  (P : StandardLeviShape E.base.unitary) (hP : ∀ j, P.blocks j = B)
  (hPL : ∀ j, (E.upperLeviShape P).blocks j = B) (hB : B.reverse = B) (hi : IsEmpty (MiddleBlock B))
  (ε : ∀ j : LeadingBlock B, SphericalHeckeAlgebra (CharZeroLocalField.padicField (E.base.unitary.B w)) (r j) →ₗ[ℂ] ℂ)

local notation "PL" => E.upperLeviShape P

include A in
/-- A Levi norm pair yields matching multiplier sums for arbitrary leading functionals. -/
theorem matchesMultiplierSums_of_levi (c : I → ℂ) (a : I → E.base.standardLevi P)
    (d : I' → ℂ) (b : I' → E.upper.standardLevi PL)
    (h : IsLeviNormPair E P (levelCombination (E.base.leviLevel P) c a)
      (levelCombination (E.upper.leviLevel PL) d b)) :
    E.MatchesMultiplierSums (E.baseMultiplierTest hE w B r hr P hP hB hi ε c a)
      (E.upperMultiplierTest hE w B r hr P hPL hB hi ε d b) := by
  intro t m u u' hu hu'
  have hf := eq_baseMultiplierSum t m _ _ hu
  have hg := E.eq_upperMultiplierSum t m A _ _ hu'
  exact hf.trans ((congrArg (sphericalOrbital (isRegularSemisimple_generalLinear_one _) m rfl)
    (E.eq_sum_transferredMultiplierTest A hE w B r hr P hP hPL hB hi ε c a d b h)).trans hg.symm)

end UnramifiedSimilitudeDatum
end Langlands.BaseChange.Unitary
