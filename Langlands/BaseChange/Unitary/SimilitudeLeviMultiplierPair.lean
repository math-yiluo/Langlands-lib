import Langlands.BaseChange.Unitary.SimilitudeLeviMiddleNormPair

/-! # Norm pairs on the multiplier factor of the Levi -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 500000

open Topology Langlands.HarmonicAnalysis Langlands.Shimura Langlands.GeneralLinear Langlands.Unramified
open scoped BigOperators

namespace Langlands.BaseChange.Unitary.UnramifiedSimilitudeDatum

open SimilitudeModel

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n] (E : UnramifiedSimilitudeDatum F n)
  (hE : IsField E.base.M) (w : E.base.unitary.W)
  {I J : Type*} [Fintype I] [Fintype J]

local notation "KP" => CharZeroLocalField.padicField (E.base.unitary.B w)
local notation "O" => (LocalFieldData.ofInstances F).Integers
local notation "hO" => HasCompactPowers.iff_mem_integers (LocalFieldData.ofInstances F)
local notation "OL" => E.extension.integralCoefficients
local notation "hOL" => E.extension.hasCompactPowers_iff

private local instance : T2Space F := (LocalFieldData.ofInstances F).fieldT2
private local instance (i : E.extension.I) : T2Space (E.extension.B i) := (E.extension.localData i).fieldT2
private local instance : SecondCountableTopology F := (LocalFieldData.ofInstances F).secondCountableTopology
private local instance (i : E.extension.I) : SecondCountableTopology (E.extension.B i) :=
  (E.extension.localData i).secondCountableTopology
private local instance : SecondCountableTopology E.extension.L :=
  inferInstanceAs (SecondCountableTopology (∀ i, E.extension.B i))

variable (B : BlockShape n) (r : LeadingBlock B → ℕ)
  (hr : ∀ j : LeadingBlock B, B.size j.val = r j + 1)
variable (P : StandardLeviShape E.base.unitary)
  (hP : ∀ v, P.blocks v = B) (hPL : ∀ v, (E.upperLeviShape P).blocks v = B)
  (hB : B.reverse = B) (hM : IsEmpty (MiddleBlock B))

local notation "PL" => E.upperLeviShape P
variable (ε : ∀ j : LeadingBlock B, SphericalHeckeAlgebra (CharZeroLocalField.padicField (E.base.unitary.B w)) (r j) →ₗ[ℂ] ℂ)
  (c : I → ℂ) (a : I → E.base.standardLevi P) (d : J → ℂ) (b : J → E.upper.standardLevi (E.upperLeviShape P))

local notation "e₀" => E.base.leviProductEquivMultiplier B P hP hB hM
local notation "e₁" => E.upper.leviProductEquivMultiplier B PL hPL hB hM
local notation "ho" => (show IsOpen (↑(O) : Set F) from (LocalFieldData.ofInstances F).isOpen_integers)
local notation "hc" => (show IsCompact (↑(O) : Set F) from (LocalFieldData.ofInstances F).isCompact_integers)
local notation "hoL" => E.extension.isOpen_integralCoefficients
local notation "hcL" => E.extension.isCompact_integralCoefficients

/-- Coefficients on the base multiplier after applying the leading functionals. -/
def baseMultiplierWeights (l : I) : ℂ :=
  c l * ∏ j : LeadingBlock B, ε j (E.baseLeadingTest hE w (hr j) ((e₀ (a l)).1 j))

/-- Coefficients on the upper multiplier after applying transfer on the leading factors. -/
def upperMultiplierWeights (l : J) : ℂ :=
  d l * ∏ j : LeadingBlock B, ε j (E.transferredLeadingTest hE w (hr j) ((e₁ (b l)).1 j))

set_option maxHeartbeats 3000000 in
/-- The two weighted expansions agree on unramified multiplier characters
related by the scalar norm. -/
theorem multiplierSatakeTransform_weights
    (h : IsLeviNormPair E P (levelCombination (E.base.leviLevel P) c a)
      (levelCombination (E.upper.leviLevel PL) d b))
    (β : (⊤ : Subgroup Fˣ) →* ℂˣ)
    (hβ : ∀ t : (⊤ : Subgroup Fˣ), t.val ∈ (O).toSubmonoid.units → β t = 1) :
    (∑ l, E.baseMultiplierWeights hE w B r hr P hP hB hM ε c a l *
      multiplierSatakeTransform (S := F) O ho hc (levelDoubleCoset (multiplierLevel (S := F) O ho hc) (e₀ (a l)).2) β) =
    ∑ l, E.upperMultiplierWeights hE w B r hr P hPL hB hM ε d b l *
      multiplierSatakeTransform OL hoL hcL (levelDoubleCoset (multiplierLevel OL hoL hcL) (e₁ (b l)).2)
        (β.comp E.scalarNormTop) := by
  unfold baseMultiplierWeights upperMultiplierWeights
  simp only [mul_right_comm _ (∏ _ : LeadingBlock B, _) _]
  refine E.leadingTest_separation hE w B r hr _ _
    (fun l => (e₀ (a l)).1) (fun l => (e₁ (b l)).1) ?_ ε
  intro α α' hα hnorm
  let χ := E.base.productMultiplierUnramifiedCharacter B P hP hB O hO hM α hα β hβ
  have hcomp := E.productMultiplierCharacter_torusNorm B P hP hPL hB hM α α'
    (fun s j => hnorm j _ _ (E.leviTorusEquivMultiplier_torusNorm_leading B P hP hPL hB hM s j)) β
  exact (E.base.leviSatakeTransform_sum_multiplier B P hP hB O hO α χ c a ho hc hM β rfl).symm.trans
    ((h.2.2 χ).trans (E.upper.leviSatakeTransform_sum_multiplier B PL hPL hB OL hOL α'
      (E.upperLeviCharacter χ) d b hoL hcL hM (β.comp E.scalarNormTop) hcomp))

end Langlands.BaseChange.Unitary.UnramifiedSimilitudeDatum
