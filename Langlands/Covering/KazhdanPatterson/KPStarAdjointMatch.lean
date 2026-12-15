import Langlands.Covering.KazhdanPatterson.KPMatchedLiftTrace
import Langlands.BaseChange.KappaLiftInversionMatching
import Langlands.BaseChange.TwistedSupercuspidalCuspFormMatchingReduction

/-! # Adjoint stability of normalized orbital matching -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open MeasureTheory JacquetLanglands BaseChange QuotientIntegration TraceFormula
open NormalizedTwoCocycle.Extension (projection projection_sectionMap sectionMap)
open scoped ComplexConjugate
attribute [local instance] trivialCoefficientAction
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n r : ℕ} {hn : (n : F) ≠ 0}
  {κ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}

/-- In odd degree inversion commutes with the corrected star lift. -/
theorem kpTwistedStarMap_inv_of_odd (hn : (n : F) ≠ 0) (ho : Odd n)
    (κ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (x : GeneralLinear r F) :
    kpTwistedStarMap hn κ H c x⁻¹ = (kpTwistedStarMap hn κ H c x)⁻¹ := by
  let σ := κ.pointwiseMul (determinantTwist H c)
  have hA (a : rootsOfUnity n F) : a ^ n = 1 := Subtype.ext a.property
  have hl (g : GeneralLinear r F) : kpTwistedStarMap hn κ H c g = kpNthPowerLift σ n g := by
    obtain ⟨m, hm⟩ := ho
    have he : n * (n - 1) / 2 = n * m := by
      rw [show n - 1 = 2 * m by omega, show n * (2 * m) = 2 * (n * m) by ring,
        Nat.mul_div_cancel_left _ two_pos]
    rw [kpTwistedStarMap, kpDeterminantStarCorrection, he, Nat.cast_mul,
      show -(c * ((n : ℤ) * (m : ℤ))) = (n : ℤ) * (-(c * (m : ℤ))) by ring,
      zpow_mul, zpow_natCast, hA, one_zpow, map_one, one_mul, kpStarMap,
      dite_eq_right (Nat.not_even_iff_odd.mpr ⟨m, hm⟩)]
  have hi := pow_eq_kpNthPowerLift σ hA (sectionMap σ x)⁻¹
  rw [map_inv, projection_sectionMap, inv_pow] at hi
  rw [hl, hl]
  exact hi.symm

private theorem transport_inv {P Q : Subgroup (GeneralLinear r F)} (e : P = Q)
    (ν : Measure (LeftQuotient P)) (hν : ν.Regular)
    (ht : ∀ g, MeasurePreserving (rightTranslate P g) ν ν) :
    let μ := Measure.map (leftQuotientEquivOfEq e) ν
    μ.Regular ∧ ∀ g, MeasurePreserving (rightTranslate Q g) μ μ := by
  subst Q
  have he : (leftQuotientEquivOfEq (rfl : P = P) : LeftQuotient P → LeftQuotient P) = id := by
    funext q
    induction q using Quotient.inductionOn with | h a => rfl
  simp only [he, Measure.map_id]
  exact ⟨hν, ht⟩

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
private theorem out_inv {P Q : Subgroup (GeneralLinear r F)} (e : P = Q)
    (q : LeftQuotient P) : Quotient.out (leftQuotientEquivOfEq e q) = Quotient.out q := by
  subst Q
  induction q using Quotient.inductionOn with | h a => rfl

/-- The involution on complex tests for a unimodular group, written on
functions so it applies to both sides of the orbital identity. -/
def kpOrbitalAdjoint {G : Type*} [Group G] (f : G → ℂ) : G → ℂ :=
  fun g => conj (f g⁻¹)

theorem kpOrbitalAdjoint_involutive {G : Type*} [Group G] :
    Function.Involutive (kpOrbitalAdjoint (G := G)) := by
  intro f
  funext g
  simp [kpOrbitalAdjoint]

/-- At the inverse class, take the simultaneous adjoint of both tests. -/
theorem KPHeckeIntegralIdentity.adjoint
    {f : GeneralLinear r F → ℂ} {ft : κ.Extension → ℂ}
    {x : GeneralLinear r F} {δ : κ.Extension}
    (hm : KPHeckeIntegralIdentity κ f ft x⁻¹ δ⁻¹) :
    KPHeckeIntegralIdentity κ (kpOrbitalAdjoint f) (kpOrbitalAdjoint ft) x δ := by
  intro ν hν ht
  have e := glCentralizer_eq_of_eq_inv (x := x) (y := x⁻¹) rfl
  obtain ⟨hr, hp⟩ := transport_inv e ν hν ht
  have he := hm _ hr hp
  rw [inv_pow, orbitalIntegral_inv rfl e] at he
  have hd (g : GeneralLinear r F) : kpWeylDiscriminantFactor g⁻¹ = kpWeylDiscriminantFactor g := by
    rw [kpWeylDiscriminantFactor, weylDiscriminant_inv_eq, kpWeylDiscriminantFactor]
  rw [hd, hd] at he
  have hc : coverOrbitalIntegral κ x⁻¹ δ⁻¹ (Measure.map (leftQuotientEquivOfEq e) ν) ft =
      coverOrbitalIntegral κ x δ ν (fun g => ft g⁻¹) := by
    unfold coverOrbitalIntegral
    rw [show Measure.map (leftQuotientEquivOfEq e) ν =
      Measure.map (leftQuotientEquivOfEq e).toMeasurableEquiv ν from rfl, integral_map_equiv]
    congr 1
    funext q
    change ft ((sectionMap κ (Quotient.out (leftQuotientEquivOfEq e q)))⁻¹ * δ⁻¹ *
      sectionMap κ (Quotient.out (leftQuotientEquivOfEq e q))) = _
    rw [out_inv]
    simp only [mul_inv_rev, inv_inv, mul_assoc]
  rw [hc] at he
  have h := congrArg (starRingEnd ℂ) he
  simp only [map_mul, Complex.conj_ofReal, coverOrbitalIntegral, orbitalIntegral,
    twistedOrbitalIntegral, ← integral_conj] at h
  unfold kpOrbitalAdjoint coverOrbitalIntegral orbitalIntegral twistedOrbitalIntegral
  convert h using 2
  congr 1
  funext q
  induction q using Quotient.inductionOn with | h a => rfl

/-- Simultaneous adjoints preserve matching on all regular powers in odd degree. -/
theorem KPStarOrbitalMatch.adjoint [CharZero F] (ho : Odd n)
    {f : GeneralLinear r F → ℂ} {ft : (κ.pointwiseMul (determinantTwist H c)).Extension → ℂ}
    (hm : KPStarOrbitalMatch hn κ H c f ft) :
    KPStarOrbitalMatch hn κ H c (kpOrbitalAdjoint f) (kpOrbitalAdjoint ft) := by
  intro x hx
  apply KPHeckeIntegralIdentity.adjoint
  rw [← kpTwistedStarMap_inv_of_odd hn ho]
  exact hm _ (by rw [inv_pow]; exact BaseChange.isRegularSemisimple_inv hx)

end Langlands.KazhdanPatterson
