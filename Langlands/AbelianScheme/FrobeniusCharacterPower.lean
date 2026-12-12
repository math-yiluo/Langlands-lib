import Langlands.AbelianScheme.PrimeLocalEndomorphismIntegrality
import Langlands.AbelianScheme.FiniteFieldFrobeniusBaseChange
import Langlands.AbelianVariety.FiniteField.FrobeniusTatePowerPolynomial
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.RingTheory.Localization.Integral

/-! # Comparing genuine Frobenius values on a virtual Frobenius fibre -/

noncomputable section

open CategoryTheory AlgebraicGeometry

universe u w

namespace Langlands.AbelianScheme

variable {p : ℕ} [Fact p.Prime] {Ω : Type w} [Field Ω] [CharZero Ω]

local notation "Rp" => PrimeLocalIntegers p
local notation "rat" => PrimeLocalIntegers.toRat p

/-- Integrality over the standard image of the prime-local integers in a
characteristic-zero field. -/
def IsIntegralAtRationalPrime (x : Ω) : Prop :=
  let _ : Algebra Rp Ω := ((algebraMap ℚ Ω).comp rat).toAlgebra
  IsIntegral Rp x

/-- A prime-local integral element is integral over \(\mathbf Z\) if an
integer power of the distinguished prime clears its denominators. -/
theorem isIntegral_of_isIntegralAtRationalPrime_of_pow_smul {x : Ω} {d : ℕ}
    (hloc : IsIntegralAtRationalPrime (p := p) x)
    (hpow : IsIntegral ℤ (((p : ℤ) ^ d) • x)) : IsIntegral ℤ x := by
  let _ : Algebra Rp Ω := ((algebraMap ℚ Ω).comp rat).toAlgebra
  let _ := IsScalarTower.of_algebraMap_eq' (R := ℤ) (S := Rp) (A := Ω) (RingHom.ext_int _ _)
  let M := (Ideal.span {(p : ℤ)}).primeCompl
  obtain ⟨m, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
    (Rₘ := Rp) M x (show IsIntegral Rp x from hloc)
  have hm' : ¬ (p : ℤ) ∣ (m : ℤ) := (PrimeLocalIntegers.mem_primeCompl_iff p _).mp m.2
  have hcop : IsCoprime (m : ℤ) (p : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_def, Int.natAbs_natCast, ← Nat.coprime_iff_gcd_eq_one]
    exact ((Nat.Prime.coprime_iff_not_dvd Fact.out).mpr (fun hd => hm' (Int.natCast_dvd.mpr hd))).symm
  obtain ⟨a, b, hab⟩ := hcop.pow_right (n := d)
  have hsum : IsIntegral ℤ ((a * (m : ℤ) + b * (p : ℤ) ^ d) • x) := by
    rw [add_smul, mul_smul, mul_smul]
    exact (IsIntegral.smul a (show IsIntegral ℤ ((m : ℤ) • x) from hm)).add
      (IsIntegral.smul b hpow)
  simpa only [hab, one_smul] using hsum

section Characters

variable {k : Type u} [Field k] {A : AbelianScheme (Spec (CommRingCat.of k))}

private theorem isIntegralAtRationalPrime_character (H : Subalgebra ℚ (End0 A))
    (ψ : H →ₐ[ℚ] Ω) (a : EndP p A) (ha : endPToEnd0 p A a ∈ H) :
    IsIntegralAtRationalPrime (p := p) (ψ ⟨_, ha⟩) := by
  obtain ⟨P, hP, hroot⟩ := exists_monic_endPToEnd0_character_annihilator H ψ a ha
  let _ : Algebra Rp Ω := ((algebraMap ℚ Ω).comp rat).toAlgebra
  exact ⟨P, hP, hroot⟩

/-- Let a power of the virtual endomorphism be the product of a prime-local
unit and a genuine Frobenius power. Two characters agreeing on the virtual
endomorphism agree on a positive power of the genuine one if the two
genuine values satisfy the indicated Weil integrality and norm conditions. -/
theorem exists_character_genuine_pow_eq [NumberField Ω]
    (H : Subalgebra ℚ (End0 A)) (ψ₁ ψ₂ : H →ₐ[ℚ] Ω) (x z : H) (n d : ℕ)
    (c : (EndP p A)ˣ)
    (hc : endPToEnd0 p A (c : EndP p A) ∈ H)
    (hc' : endPToEnd0 p A (↑c⁻¹ : EndP p A) ∈ H)
    (hfactor : x ^ n = (⟨_, hc⟩ : H) * z) (heq : ψ₁ x = ψ₂ x)
    (hz₂ : ψ₂ z ≠ 0) (hint : IsIntegral ℤ (ψ₁ z))
    (hint' : IsIntegral ℤ ((p : Ω) ^ d / ψ₂ z))
    (hnorm : ∀ i : Ω →+* ℂ, ‖i (ψ₁ z)‖ = ‖i (ψ₂ z)‖) :
    ∃ r : ℕ, 0 < r ∧ ψ₁ z ^ r = ψ₂ z ^ r := by
  let y : H := ⟨_, hc⟩
  let y' : H := ⟨_, hc'⟩
  have hinv : y' * y = 1 := by
    apply Subtype.val_injective (p := (· ∈ H))
    change endPToEnd0 p A (↑c⁻¹ : EndP p A) * endPToEnd0 p A (c : EndP p A) = 1
    rw [← map_mul, Units.inv_mul, map_one]
  have heq' : ψ₁ y * ψ₁ z = ψ₂ y * ψ₂ z := by
    rw [← map_mul, ← map_mul, ← hfactor, map_pow, map_pow, heq]
  have hratio : ψ₁ z / ψ₂ z = ψ₁ y' * ψ₂ y := by
    apply (div_eq_iff hz₂).mpr
    calc
      _ = ψ₁ ((y' * y) * z) := by rw [hinv, one_mul]
      _ = ψ₁ y' * (ψ₁ y * ψ₁ z) := by rw [map_mul, map_mul, mul_assoc]
      _ = _ := by rw [heq', mul_assoc]
  have hi₁ := isIntegralAtRationalPrime_character (p := p) H ψ₁ (↑(c⁻¹) : EndP p A) hc'
  have hi₂ := isIntegralAtRationalPrime_character (p := p) H ψ₂ c hc
  have hir : IsIntegralAtRationalPrime (p := p) (ψ₁ z / ψ₂ z) := by
    rw [hratio]
    let _ : Algebra Rp Ω := ((algebraMap ℚ Ω).comp rat).toAlgebra
    exact IsIntegral.mul (show IsIntegral Rp (ψ₁ y') from hi₁) (show IsIntegral Rp (ψ₂ y) from hi₂)
  have hip : IsIntegral ℤ (((p : ℤ) ^ d) • (ψ₁ z / ψ₂ z)) := by
    convert hint.mul hint' using 1
    simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_natCast, div_eq_mul_inv]
    ring
  have hi := isIntegral_of_isIntegralAtRationalPrime_of_pow_smul hir hip
  have hh (i : Ω →+* ℂ) : ‖i (ψ₁ z / ψ₂ z)‖ = 1 := by
    rw [map_div₀, norm_div, hnorm i, div_self (norm_ne_zero_iff.mpr ((map_ne_zero i).mpr hz₂))]
  obtain ⟨r, hr, he⟩ := NumberField.Embeddings.pow_eq_one_of_norm_eq_one Ω ℂ hi hh
  refine ⟨r, hr, ?_⟩
  rw [div_pow] at he
  simpa only [one_mul] using (div_eq_iff (pow_ne_zero _ hz₂)).mp he

end Characters

section Genuine

set_option quotPrecheck false

open Polynomial
open Langlands.AbelianVariety.FrobeniusWeil Langlands.Cohomology.Weights

variable {F k : Type u} [Field F] [Finite F] [Field k] [Algebra F k] [NumberField Ω]

local notation "baseMap" => Spec.map (CommRingCat.ofHom (algebraMap F k))
local notation "Ak" A:max => (baseChange baseMap).obj A
local notation "π" A:max => endToEnd0 (Ak A) (baseChangedFieldFrobenius (L := k) A)

private theorem isIntegral_int_of_injective_map {R S : Type*} [Ring R] [Ring S]
    (f : R →+* S) (hf : Function.Injective f) {x : R} (h : IsIntegral ℤ (f x)) :
    IsIntegral ℤ x :=
  (isIntegral_algHom_iff f.toIntAlgHom hf).mp h

private theorem complex_character_genuineFrobeniusPow (A : AbelianScheme (Spec (.of F)))
    (H : Subalgebra ℚ (End0 (Ak A))) (ψ : H →ₐ[ℚ] ℂ) (z : H) {d : ℕ} (hd : 0 < d)
    (hz : (z : End0 (Ak A)) = (π A) ^ d) :
    IsIntegral ℤ (ψ z) ∧ ‖ψ z‖ = Real.sqrt (Nat.card F ^ d : ℕ) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let Q := rationalTateFrobeniusPowWeilPolynomial A 2 hd
  let j := (rationalBaseChangeEnd baseMap A).comp (frobeniusAlgebraInclusion A)
  let f := frobeniusAlgebraGenerator A
  have hj : j f = π A := by
    change rationalBaseChangeEnd baseMap A (frobeniusAlgebraInclusion A f) = _
    rw [frobeniusAlgebraInclusion_generator]
    exact rationalBaseChangeEnd_ofEnd _ _ _
  have hann : aeval (j (f ^ d)) Q.val = 0 := by
    change aeval (j (f ^ d)) (minpoly ℚ (f ^ d)) = 0
    exact minpoly.aeval_algHom ℚ j (f ^ d)
  have hzann : aeval z Q.val = 0 := by
    apply Subtype.val_injective (p := (· ∈ H))
    change H.val (aeval z Q.val) = H.val 0
    rw [map_zero, ← aeval_algHom_apply]
    change aeval (z : End0 (Ak A)) Q.val = 0
    rw [hz, ← hj, ← map_pow]
    exact hann
  have hψ := congrArg ψ hzann
  rw [map_zero, ← aeval_algHom_apply] at hψ
  have hw := (Q.property.2.2.2 _ hψ).hasComplexWeight
  refine ⟨?_, ?_⟩
  · let _ := (homFiniteFreeField k (Ak A) (Ak A)).2
    let _ : Module.Finite ℤ (End (Ak A)) :=
      Module.Finite.equiv (End.linearEquiv (R := ℤ) (X := Ak A)).symm
    have hfInt : IsIntegral ℤ (baseChangedFieldFrobenius (L := k) A) :=
      IsIntegral.of_finite ℤ _
    have hπ : @IsIntegral ℤ (End0 (Ak A)) _ _ (Ring.toIntAlgebra _) ((π A) ^ d) := by
      rw [← map_pow]
      exact isIntegral_int_map (endToEnd0 (Ak A))
        ((isIntegral_int_iff _ (Ring.toIntAlgebra _) _).mp (hfInt.pow d))
    have hzi : @IsIntegral ℤ H _ _ (Ring.toIntAlgebra H) z :=
      isIntegral_int_of_injective_map H.val.toRingHom Subtype.val_injective
        (show @IsIntegral ℤ (End0 (Ak A)) _ _ (Ring.toIntAlgebra _) (z : End0 (Ak A)) by
          rw [hz]
          exact hπ)
    exact isIntegral_int_map ψ.toRingHom hzi
  · simpa only [HasComplexWeight, radius, Real.sqrt_eq_rpow, Int.cast_one] using hw

/-- Every field-valued character of the genuine Frobenius power has
the norm of a Weil number. Its value and the field cardinality to the
same power divided by its value are algebraic integers. -/
theorem character_genuineFrobeniusPow_arithmetic (A : AbelianScheme (Spec (.of F)))
    (H : Subalgebra ℚ (End0 (Ak A))) (ψ : H →ₐ[ℚ] Ω) (z : H) {d : ℕ} (hd : 0 < d)
    (hz : (z : End0 (Ak A)) = (π A) ^ d) :
    ψ z ≠ 0 ∧ IsIntegral ℤ (ψ z) ∧ IsIntegral ℤ ((Nat.card F ^ d : ℕ) / ψ z) ∧
      ∀ i : Ω →+* ℂ, ‖i (ψ z)‖ = Real.sqrt (Nat.card F ^ d : ℕ) := by
  let q := Nat.card F ^ d
  have hq : 0 < (q : ℝ) := by exact_mod_cast Nat.pow_pos Finite.card_pos
  have hnorm (i : Ω →+* ℂ) : ‖i (ψ z)‖ = Real.sqrt q :=
    (complex_character_genuineFrobeniusPow A H (i.toRatAlgHom.comp ψ) z hd hz).2
  let i : Ω →+* ℂ := (IsAlgClosed.lift (R := ℚ) : Ω →ₐ[ℚ] ℂ).toRingHom
  have hval0 : i (ψ z) ≠ 0 := by
    intro he
    have hnorm' := hnorm i
    rw [he, norm_zero] at hnorm'
    exact (Real.sqrt_pos.2 hq).ne' hnorm'.symm
  have hI : IsIntegral ℤ (i (ψ z)) :=
    (complex_character_genuineFrobeniusPow A H (i.toRatAlgHom.comp ψ) z hd hz).1
  refine ⟨fun h => hval0 (by rw [h, map_zero]),
    (isIntegral_algHom_iff i.toIntAlgHom i.injective).mp hI, ?_, hnorm⟩
  apply (isIntegral_algHom_iff i.toIntAlgHom i.injective).mp
  change IsIntegral ℤ (i ((q : Ω) / ψ z))
  rw [map_div₀, map_natCast]
  have hconj : star (i (ψ z)) = (q : ℂ) / i (ψ z) := by
    apply (eq_div_iff hval0).mpr
    change (starRingEnd ℂ) (i (ψ z)) * i (ψ z) = (q : ℂ)
    rw [← Complex.normSq_eq_conj_mul_self, ← Complex.sq_norm, hnorm i, Real.sq_sqrt hq.le,
      Complex.ofReal_natCast]
  rw [← hconj]
  exact isIntegral_int_map (starRingEnd ℂ) hI

/-- If two characters agree on virtual Frobenius, their genuine Frobenius
values agree after raising to some common positive power. -/
theorem exists_character_finiteModel_genuine_pow_eq (A : AbelianScheme (Spec (.of F)))
    (H : Subalgebra ℚ (End0 (Ak A))) (ψ₁ ψ₂ : H →ₐ[ℚ] Ω) (x z : H) (n : ℕ)
    {d : ℕ} (hd : 0 < d) (hpF : ringChar F = p)
    (hz : (z : End0 (Ak A)) = (π A) ^ d)
    (c : (EndP p (Ak A))ˣ)
    (hc : endPToEnd0 p (Ak A) (c : EndP p (Ak A)) ∈ H)
    (hc' : endPToEnd0 p (Ak A) (↑c⁻¹ : EndP p (Ak A)) ∈ H)
    (hfactor : x ^ n = (⟨_, hc⟩ : H) * z) (heq : ψ₁ x = ψ₂ x) :
    ∃ r : ℕ, 0 < r ∧ ψ₁ z ^ r = ψ₂ z ^ r := by
  obtain ⟨_, hI₁, _, hn₁⟩ := character_genuineFrobeniusPow_arithmetic A H ψ₁ z hd hz
  obtain ⟨hz₂, _, hI₂, hn₂⟩ := character_genuineFrobeniusPow_arithmetic A H ψ₂ z hd hz
  let a := Nat.log (ringChar F) (Nat.card F)
  have hq : Nat.card F ^ d = p ^ (a * d) := by
    rw [pow_mul, ← hpF]
    exact congrArg (fun q => q ^ d) (FiniteField.ringChar_pow_log_card (k := F)).symm
  have hq' : ((Nat.card F ^ d : ℕ) : Ω) = (p : Ω) ^ (a * d) := by exact_mod_cast hq
  rw [hq'] at hI₂
  exact exists_character_genuine_pow_eq H ψ₁ ψ₂ x z n (a * d) c hc hc' hfactor heq
    hz₂ hI₁ hI₂ (fun i => (hn₁ i).trans (hn₂ i).symm)

end Genuine

end Langlands.AbelianScheme
