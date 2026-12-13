import Langlands.BaseChange.Unitary.SimilitudeLeviMultiplierEvaluation
import Langlands.BaseChange.Unitary.SimilitudeLeviMultiplierPair

/-! # Spherical transfer for the multiplier block -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000

open Topology Langlands.HarmonicAnalysis Langlands.Shimura Langlands.GeneralLinear Langlands.Unramified

namespace Langlands.BaseChange.Unitary.UnramifiedSimilitudeDatum

open SimilitudeModel
attribute [local instance high] generalLinearBorel
attribute [local instance] generalLinear_borelSpace
open private upper_factor_doubleCoset_value from Langlands.BaseChange.Unitary.SimilitudeSplitSphericalExpansion

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (E : UnramifiedSimilitudeDatum F n)
  (A : E.extension.Cycle E.generator E.degree)

local notation "K" => CharZeroLocalField.padicField F
local notation "TK" => CharZeroLocalField.topologicalData F
local notation "L" => A.fieldPadic
local notation "O" => (LocalFieldData.ofInstances F).Integers
local notation "OL" => E.extension.integralCoefficients
local notation "ho" => (show IsOpen (↑(O) : Set F) from (LocalFieldData.ofInstances F).isOpen_integers)
local notation "hc" => (show IsCompact (↑(O) : Set F) from (LocalFieldData.ofInstances F).isCompact_integers)
local notation "hoL" => E.extension.isOpen_integralCoefficients
local notation "hcL" => E.extension.isCompact_integralCoefficients

private local instance : T2Space F := (LocalFieldData.ofInstances F).fieldT2
private local instance (i : E.extension.I) : T2Space (E.extension.B i) := (E.extension.localData i).fieldT2

/-- The rank-one spherical tests in the cycle coordinates of the upper multiplier. -/
def cycleMultiplierTests (g : E.extension.Lˣ) :
    Fin (A.lengthPred + 1) → SphericalHeckeAlgebra L 0 :=
  fun j => scalarSphericalTest L (A.unitCoordinate j g)

/-- Base change of the product of the rank-one tests on the cycle. -/
def transferredMultiplierTest (g : E.extension.Lˣ) : SphericalHeckeAlgebra K 0 :=
  A.fieldBaseChange 0 (List.ofFn (E.cycleMultiplierTests A g)).prod

private theorem scalar_unitCoordinate (g : E.extension.Lˣ) (j : Fin (A.lengthPred + 1)) :
    scalarGeneralLinearEquiv (E.extension.B A.index) (A.unitCoordinate j g) =
      A.linearCoordinates 1 (scalarGeneralLinearEquiv E.extension.L g) j := by
  apply Units.ext
  ext a b
  rfl

variable [NeZero n]

theorem cycleMultiplierTests_value (g x : E.extension.Lˣ) :
    levelDoubleCoset (multiplierLevel OL hoL hcL) g x =
      A.upperSphericalTensor 0 (E.cycleMultiplierTests A g) (scalarGeneralLinearEquiv E.extension.L x) := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    rw [levelDoubleCoset_scalarGeneralLinearEquiv, A.upperSphericalTensor_apply]
    refine (upper_factor_doubleCoset_value E A 0 _ _).trans ?_
    refine Finset.prod_congr rfl fun j _ => ?_
    unfold cycleMultiplierTests scalarSphericalTest
    erw [E.scalar_unitCoordinate A g j]

omit [NeZero n] in
theorem areConcordant_transferredMultiplierTest (g : E.extension.Lˣ) :
    AreConcordant E.generator E.degree (baseIntegralLinearHaar F 1)
      (etaleIntegralLinearHaar E.extension 1)
      (A.upperSphericalTensor 0 (E.cycleMultiplierTests A g))
      (fun x => sphericalValue 0 (E.transferredMultiplierTest A g) x) := by
  rw [funext (A.upperSphericalTensor_apply 0 (E.cycleMultiplierTests A g))]
  exact A.areConcordant_sphericalTensor E.cyclic 0 (E.cycleMultiplierTests A g)

omit [NeZero n] in
/-- A rank-one Satake character can be evaluated on both multiplier transforms
using its scalar character downstairs and its norm pullback upstairs. -/
theorem exists_multiplierCharacter (z : Eigenvalues 1)
    (ω : SphericalHeckeAlgebra K 0 →ₐ[ℂ] ℂ) (hω : IsSatakeCharacter K 0 z ω) :
    ∃ β : (⊤ : Subgroup Fˣ) →* ℂˣ,
      (∀ t : (⊤ : Subgroup Fˣ), t.val ∈ (O).toSubmonoid.units → β t = 1) ∧
      (∀ g, multiplierSatakeTransform O ho hc (levelDoubleCoset (multiplierLevel O ho hc) g) β =
        ω (scalarSphericalTest K g)) ∧
      (∀ g, multiplierSatakeTransform OL hoL hcL (levelDoubleCoset (multiplierLevel OL hoL hcL) g)
        (β.comp E.scalarNormTop) = ω (E.transferredMultiplierTest A g)) := by
  obtain ⟨a, rfl⟩ := Eigenvalues.ofTuple_surjective 1 z
  have ha : a = fun _ => a 0 := funext fun j => congrArg a (Subsingleton.elim j 0)
  rw [ha] at hω
  let : TopologicalSpace (K).Carrier := (K).canonicalTopologicalData.topology
  let β := (character K (a 0)).toMonoidHom.comp (⊤ : Subgroup Fˣ).subtype
  have hβ (t : (⊤ : Subgroup Fˣ)) (ht : t.val ∈ (O).toSubmonoid.units) : β t = 1 := by
    apply scalarCharacter_trivial K (a 0) t.val
    rw [← (TK).eq_canonicalTopologicalData]
    exact ht
  refine ⟨β, hβ, ?_, ?_⟩
  · intro g
    exact (multiplierSatakeTransform_levelDoubleCoset O ho hc g β hβ).trans
      (scalarSphericalTest_satake K _ ω hω g).symm
  · intro g
    have hb (t : (⊤ : Subgroup E.extension.Lˣ)) (ht : t.val ∈ (OL).toSubmonoid.units) :
        (β.comp E.scalarNormTop) t = 1 := by
      change character K (a 0) (E.scalarNorm t.val) = 1
      rw [E.character_scalarNorm A]
      refine Finset.prod_eq_one fun j _ => scalarCharacter_trivial L _ _ ?_
      rw [← A.fieldPadicData.eq_canonicalTopologicalData]
      have hu := (Submonoid.mem_units_iff _ t.val).mp ht
      exact (Submonoid.mem_units_iff _ _).mpr ⟨(A.coordinates_integral_iff t.val.val).mpr hu.1 j,
        (A.coordinates_integral_iff t.val.inv).mpr hu.2 j⟩
    rw [multiplierSatakeTransform_levelDoubleCoset _ _ _ _ _ hb]
    obtain ⟨υ, hυ⟩ := (satakeCharacter _ L 0).1 ((Eigenvalues.ofTuple (fun _ : Fin 1 => a 0)).power A.fieldDegree)
    have hcomp := A.fieldBaseChange_spec 0 _ ω υ hω hυ
    rw [Eigenvalues.power_ofTuple] at hυ
    change (character K (a 0) (E.scalarNorm g) : ℂ) =
      (ω.comp (A.fieldBaseChange 0)) (List.ofFn (E.cycleMultiplierTests A g)).prod
    rw [hcomp, map_list_prod, List.map_ofFn, List.prod_ofFn, E.character_scalarNorm A, Units.coe_prod]
    exact Finset.prod_congr rfl fun j _ => (scalarSphericalTest_satake L _ υ hυ _).symm

variable (hE : IsField E.base.M) (w : E.base.unitary.W)
  {I J : Type*} [Fintype I] [Fintype J]
  (B : BlockShape n) (r : LeadingBlock B → ℕ)
  (hr : ∀ j : LeadingBlock B, B.size j.val = r j + 1)
  (P : StandardLeviShape E.base.unitary)
  (hP : ∀ v, P.blocks v = B) (hPL : ∀ v, (E.upperLeviShape P).blocks v = B)
  (hB : B.reverse = B) (hM : IsEmpty (MiddleBlock B))
  (ε : ∀ j : LeadingBlock B, SphericalHeckeAlgebra (CharZeroLocalField.padicField (E.base.unitary.B w)) (r j) →ₗ[ℂ] ℂ)
  (c : I → ℂ) (a : I → E.base.standardLevi P) (d : J → ℂ) (b : J → E.upper.standardLevi (E.upperLeviShape P))

local notation "PL" => E.upperLeviShape P
local notation "e₀" => E.base.leviProductEquivMultiplier B P hP hB hM
local notation "e₁" => E.upper.leviProductEquivMultiplier B PL hPL hB hM

set_option maxHeartbeats 2500000 in
/-- After applying the leading functionals, the base multiplier test is the
weighted sum of the transferred upper tests in the rank-one spherical algebra. -/
theorem eq_sum_transferredMultiplierTest
    (h : IsLeviNormPair E P (levelCombination (E.base.leviLevel P) c a)
      (levelCombination (E.upper.leviLevel PL) d b)) :
    (∑ l, E.baseMultiplierWeights hE w B r hr P hP hB hM ε c a l •
      scalarSphericalTest K (e₀ (a l)).2) =
    ∑ l, E.upperMultiplierWeights hE w B r hr P hPL hB hM ε d b l •
      E.transferredMultiplierTest A (e₁ (b l)).2 := by
  apply satakeEvaluation_injective K 0
  funext p
  obtain ⟨z, ω, hω⟩ := p
  change ω _ = ω _
  obtain ⟨β, hβ, hb, hu⟩ := E.exists_multiplierCharacter A z ω hω
  have hw := E.multiplierSatakeTransform_weights hE w B r hr P hP hPL hB hM ε c a d b h β hβ
  simp only [map_sum, map_smul, smul_eq_mul]
  simpa only [hb, hu] using hw

end Langlands.BaseChange.Unitary.UnramifiedSimilitudeDatum
