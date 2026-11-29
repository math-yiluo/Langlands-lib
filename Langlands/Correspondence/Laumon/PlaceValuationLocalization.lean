import Langlands.MathlibBase
import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
import WeilConjectures.RingTheory.StrictlyHenselianNormal

/-! # The valuation ring at a prime of an integral closure -/

open IsLocalRing
open scoped WithZero

namespace Langlands.Henniart.Laumon

private theorem exists_mul_eq_of_valuation_le_one_finite
    {R K E Γ : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [Field E] [Algebra K E] [Algebra R E] [IsScalarTower R K E]
    [FiniteDimensional K E] [Algebra.IsSeparable K E]
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation E Γ) [v.IsNontrivial]
    (P : Ideal (integralClosure R E)) [P.IsPrime] (hP : P ≠ ⊥)
    (hv : ∀ a : integralClosure R E, v a ≤ 1 ∧ (a ∈ P ↔ v a < 1))
    {x : E} (hx : v x ≤ 1) :
    ∃ a b : integralClosure R E, b ∉ P ∧ x * (b : E) = (a : E) := by
  let S := integralClosure R E
  let A := Localization.AtPrime P
  let i : A →+* E := P.atPrimeToField
  let : Algebra A E := i.toAlgebra
  have hi (a : S) : algebraMap A E (algebraMap S A a) = (a : E) :=
    P.atPrimeToField_algebraMap a
  have : IsScalarTower S A E := IsScalarTower.of_algebraMap_eq fun a ↦ (hi a).symm
  have : IsDedekindDomain S := integralClosure.isDedekindDomain R K E
  have : IsFractionRing S E := integralClosure.isFractionRing_of_finite_extension K E
  have : IsFractionRing A E :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization P.primeCompl A E
  have : IsDiscreteValuationRing A :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain S hP A
  let w := ((IsDiscreteValuationRing.maximalIdeal A).valuation E)
  have : IsDiscreteValuationRing w.valuationSubring :=
    IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing
      (IsDiscreteValuationRing.equivValuationSubring (A := A) (K := E))
  have hm : Subring.map (algebraMap A E) ⊤ = w.valuationSubring.toSubring :=
    IsDiscreteValuationRing.map_algebraMap_eq_valuationSubring
  have hle (c : A) : v (algebraMap A E c) ≤ 1 := by
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj P.primeCompl c
    have h := congrArg (algebraMap A E) hab
    rw [map_mul, hi, hi] at h
    have hb : v (b : S) = 1 :=
      le_antisymm (hv b).1 (le_of_not_gt fun hlt ↦ b.property ((hv b).2.mpr hlt))
    have hvh := congrArg v h
    rw [map_mul, hb, mul_one] at hvh
    exact hvh.le.trans (hv a).1
  have heq : w.valuationSubring = v.valuationSubring := by
    apply ValuationSubring.eq_of_le_of_ne_top
    · intro z hz
      change z ∈ w.valuationSubring.toSubring at hz
      rw [← hm] at hz
      obtain ⟨c, _, rfl⟩ := Subring.mem_map.mp hz
      exact hle c
    · exact fun h ↦ ((Valuation.valuationSubring_eq_top_iff v).mp h) inferInstance
  have hx' : x ∈ w.valuationSubring.toSubring := by
    rw [heq]
    exact hx
  rw [← hm] at hx'
  obtain ⟨c, _, rfl⟩ := Subring.mem_map.mp hx'
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj P.primeCompl c
  refine ⟨a, b, b.property, ?_⟩
  have h := congrArg (algebraMap A E) hab
  rwa [map_mul, hi, hi] at h

set_option maxHeartbeats 450000 in
/-- In a separable algebraic extension of the fraction field of a Dedekind domain,
the valuation ring of a valuation centered at a nonzero base prime consists of
fractions of integral elements with denominator outside the center. -/
theorem exists_mul_eq_of_valuation_le_one
    {R K Ω Γ : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [Field Ω] [Algebra K Ω] [Algebra R Ω] [IsScalarTower R K Ω]
    [Algebra.IsSeparable K Ω] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation Ω Γ) (Q : Ideal (integralClosure R Ω)) [Q.IsPrime]
    (hv : ∀ b : integralClosure R Ω, v b ≤ 1 ∧ (b ∈ Q ↔ v b < 1))
    {r : R} (hr : r ≠ 0) (hrv : v (algebraMap R Ω r) < 1)
    {x : Ω} (hx : v x ≤ 1) :
    ∃ a b : integralClosure R Ω, b ∉ Q ∧ x * (b : Ω) = (a : Ω) := by
  let E := IntermediateField.adjoin K ({x} : Set Ω)
  have : IsScalarTower R E Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let j := algebraMap E Ω
  let X : E := ⟨x, IntermediateField.mem_adjoin_simple_self K x⟩
  have : FiniteDimensional K E :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  let S := integralClosure R E
  let g : S →+* integralClosure R Ω :=
    (j.comp S.val.toRingHom).codRestrict _ fun a ↦ a.property.algebraMap
  let P := Q.comap g
  have : P.IsPrime := Ideal.comap_isPrime g Q
  have hrE : algebraMap R E r ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply R K E]
    simpa only [map_zero] using
      (algebraMap K E).injective.ne ((IsFractionRing.injective R K).ne hr)
  have hrvE : v.comap j (algebraMap R E r) < 1 := by
    change v (algebraMap E Ω (algebraMap R E r)) < 1
    rwa [← IsScalarTower.algebraMap_apply R E Ω]
  have : (v.comap j).IsNontrivial :=
    (Valuation.isNontrivial_iff_exists_lt_one _).mpr ⟨_, hrE, hrvE⟩
  have hvE (a : S) : (v.comap j) a ≤ 1 ∧ (a ∈ P ↔ (v.comap j) a < 1) := hv (g a)
  have hP : P ≠ ⊥ := by
    intro h
    have hmem : algebraMap R S r ∈ P := (hvE _).2.mpr hrvE
    rw [h, Ideal.mem_bot] at hmem
    exact hrE (congrArg Subtype.val hmem)
  obtain ⟨a, b, hb, heq⟩ :=
    exists_mul_eq_of_valuation_le_one_finite (K := K) (v.comap j) P hP hvE (x := X) hx
  refine ⟨g a, g b, hb, ?_⟩
  have h := congrArg j heq
  rwa [map_mul] at h

end Langlands.Henniart.Laumon
