import Langlands.AbelianScheme.FrobeniusCharacterPower
import Mathlib.NumberTheory.NumberField.CMField
import Batteries.Tactic.OpenPrivate

/-! # Comparing a CM Weil factor and a genuine Frobenius -/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open scoped ComplexConjugate

namespace Langlands.AbelianScheme

open private isIntegralAtRationalPrime_character from Langlands.AbelianScheme.FrobeniusCharacterPower

variable {p : ℕ} [hp : Fact p.Prime] {M : Type} [Field M] [NumberField M]

private theorem integral_of_denominator (x : M) (d : ℕ) (hd : d.Coprime p)
    (hx : IsIntegral ℤ ((d : M) * x)) : IsIntegralAtRationalPrime (p := p) x := by
  let R := PrimeLocalIntegers p
  let : Algebra R M := ((algebraMap ℚ M).comp (PrimeLocalIntegers.toRat p)).toAlgebra
  let := IsScalarTower.of_algebraMap_eq' (R := ℤ) (S := R) (A := M) (RingHom.ext_int _ _)
  obtain ⟨u, hu⟩ := PrimeLocalIntegers.isUnit_natCast p hd
  have hi : IsIntegral R (algebraMap R M (↑u⁻¹ : R) * ((d : M) * x)) :=
    isIntegral_algebraMap.mul hx.tower_top
  rw [← map_natCast (algebraMap R M), ← hu, ← mul_assoc, ← map_mul, Units.inv_mul,
    map_one, one_mul] at hi
  exact hi

variable [IsCMField M]

/-- The factorization of a power of a virtual generator by an integral
Weil number, with a prime-to-`p` denominator for the inverse correction. -/
structure CMFrobeniusPowerFactor (p : ℕ) (r : ℕ) (g : M) where
  s : ℕ
  positive : 0 < s
  π : 𝓞 M
  t : Mˣ
  power : g ^ s = (π : M) * (t : M)
  weil : (π : M) * IsCMField.complexConj M π = (p : M) ^ (r * s)
  denominator : ∃ d : ℕ, d.Coprime p ∧ IsIntegral ℤ ((d : M) * (↑(t⁻¹) : M))

namespace CMFrobeniusPowerFactor

variable {r : ℕ} {g : M} (W : CMFrobeniusPowerFactor p r g)

omit hp in
private theorem norm_pi_pow (i : M →+* ℂ) (n : ℕ) :
    ‖i ((W.π : M) ^ n)‖ = Real.sqrt ((p : ℝ) ^ (r * W.s * n)) := by
  have h := congrArg i W.weil
  rw [map_mul, IsCMField.complexEmbedding_complexConj, Complex.mul_conj, ← Complex.sq_norm,
    map_pow, map_natCast] at h
  have h' : ‖i (W.π : M)‖ ^ 2 = (p : ℝ) ^ (r * W.s) := by exact_mod_cast h
  rw [map_pow, norm_pow, ← Real.sqrt_sq (pow_nonneg (norm_nonneg _) n), ← pow_mul,
    mul_comm n, pow_mul, h', ← pow_mul]

private theorem compare {a n d : ℕ} (he : a * d = r * n) (z : M) (hz : z ≠ 0)
    (hi : IsIntegral ℤ ((p : M) ^ (a * d) / z))
    (hn : ∀ i : M →+* ℂ, ‖i z‖ = Real.sqrt ((p : ℝ) ^ (a * d)))
    (c : M) (hc : IsIntegralAtRationalPrime (p := p) c) (h : g ^ n = c * z) :
    ∃ m : ℕ, 0 < m ∧ (W.π : M) ^ (n * m) = z ^ (W.s * m) := by
  let y := (W.π : M) ^ n / z ^ W.s
  have hy : y = c ^ W.s * (↑(W.t⁻¹) : M) ^ n := by
    apply (div_eq_iff (pow_ne_zero _ hz)).mpr
    calc
      _ = ((W.π : M) * (W.t : M)) ^ n * (↑(W.t⁻¹) : M) ^ n := by
        rw [← mul_pow, mul_assoc, Units.mul_inv, mul_one]
      _ = _ := by rw [← W.power, ← pow_mul, mul_comm W.s, pow_mul, h, mul_pow]; ring
  have hyi : IsIntegralAtRationalPrime (p := p) y := by
    obtain ⟨l, hl, htl⟩ := W.denominator
    have ht := integral_of_denominator _ l hl htl
    rw [hy]
    let R := PrimeLocalIntegers p
    let : Algebra R M := ((algebraMap ℚ M).comp (PrimeLocalIntegers.toRat p)).toAlgebra
    exact ((show IsIntegral R c from hc).pow _).mul ((show IsIntegral R _ from ht).pow _)
  have hyp : IsIntegral ℤ (((p : ℤ) ^ (a * d * W.s)) • y) := by
    convert ((RingOfIntegers.isIntegral_coe W.π).pow n).mul (hi.pow W.s) using 1
    simp only [y, zsmul_eq_mul, Int.cast_pow, Int.cast_natCast, div_pow, pow_mul (p : M) (a * d)]
    ring
  have hh (i : M →+* ℂ) : ‖i y‖ = 1 := by
    unfold y
    have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.out.pos
    rw [map_div₀, norm_div, W.norm_pi_pow, map_pow, norm_pow, hn,
      div_eq_one_iff_eq (by positivity), Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity),
      ← pow_mul, mul_comm W.s 2, pow_mul _ 2, Real.sq_sqrt (by positivity), ← pow_mul, he,
      mul_right_comm r W.s]
  obtain ⟨m, hm, hy1⟩ := Embeddings.pow_eq_one_of_norm_eq_one M ℂ
    (isIntegral_of_isIntegralAtRationalPrime_of_pow_smul hyi hyp) hh
  unfold y at hy1
  rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ (pow_ne_zero _ hz)), ← pow_mul, ← pow_mul] at hy1
  exact ⟨m, hm, hy1⟩

set_option quotPrecheck false

universe u
variable {F k : Type u} [Field F] [Finite F] [Field k] [Algebra F k]

local notation "baseMap" => Spec.map (CommRingCat.ofHom (algebraMap F k))
local notation "Ak" A:max => (baseChange baseMap).obj A
local notation "frobK" A:max => endToEnd0 (Ak A) (baseChangedFieldFrobenius (L := k) A)

/-- Suppose the genuine Frobenius power belongs to the field action and the
virtual generator differs from it in matching degree by a prime-local
endomorphism. Then the CM factor acts as a genuine Frobenius after powers. -/
theorem exists_power_eq (A : AbelianScheme (Spec (.of F)))
    (ρ : M →ₐ[ℚ] End0 (Ak A)) (hρ : Function.Injective ρ)
    {a n d : ℕ} (hF : Nat.card F = p ^ a) (hd : 0 < d) (he : a * d = r * n)
    (z : M) (hz : ρ z = (frobK A) ^ d) (c : EndP p (Ak A))
    (hc : ρ (g ^ n) = endPToEnd0 p _ c * (frobK A) ^ d) :
    ∃ m : ℕ, 0 < m ∧ ρ ((W.π : M) ^ (n * m)) = (frobK A) ^ (d * (W.s * m)) := by
  let e := AlgEquiv.ofInjective ρ hρ
  obtain ⟨hz0, -, hi, hn⟩ := character_genuineFrobeniusPow_arithmetic A ρ.range
    e.symm.toAlgHom (e z) hd hz
  simp only [AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply, hF, ← pow_mul, Nat.cast_pow]
    at hz0 hi hn
  let b := g ^ n / z
  have hb : g ^ n = b * z := (div_mul_cancel₀ _ hz0).symm
  have hb' : ρ b = endPToEnd0 p _ c := by
    apply ((isUnit_iff_ne_zero.mpr hz0).map ρ).mul_left_inj.mp
    rw [← map_mul, ← hb, hz, hc]
  have hbc : (⟨_, show endPToEnd0 p _ c ∈ ρ.range from ⟨b, hb'⟩⟩ : ρ.range) = e b :=
    Subtype.ext hb'.symm
  have hbi := isIntegralAtRationalPrime_character ρ.range e.symm.toAlgHom c ⟨b, hb'⟩
  rw [hbc, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply] at hbi
  obtain ⟨m, hm, hm'⟩ := W.compare he z hz0 hi hn b hbi hb
  exact ⟨m, hm, by rw [hm', map_pow, hz, pow_mul _ d]⟩


end CMFrobeniusPowerFactor
end Langlands.AbelianScheme
