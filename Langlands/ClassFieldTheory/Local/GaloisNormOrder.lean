import Langlands.ClassFieldTheory.Local.LocalFieldIntegerExtension
import Langlands.GaloisCohomology.Local.Arithmetic.Uniqueness
import Mathlib.RingTheory.Norm.Transitivity

/-!
# Orders of norms, ramification and residue fields of Galois extensions of local fields

For a finite Galois extension `L/K` of nonarchimedean local fields with compatible valuative
relations, with ramification factor `e` (`localRamificationFactor K L`), the normalized orders
satisfy `e · v_K(N_{L/K} x) = [L : K] · v_L(x)` for `x ∈ Lˣ`: the image of the norm in `L` is the
product of the Galois conjugates of `x`, and conjugates have the same valuation.

For a separable quadratic extension this determines the ramification factor and the residue
field from the parity of the orders of norms: if `v_K(N z)` is even for every `z ∈ Lˣ` then
`e = 1` and `#𝓀[L] = #𝓀[K]²`; if `v_K(N z)` is odd for some `z` then `e = 2` and
`#𝓀[L] = #𝓀[K]`.
-/

noncomputable section

open IsLocalRing ValuativeRel
open scoped WithZero

namespace Langlands.ClassFieldTheory.Local

universe u v

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  {L : Type v} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]

/-- Galois conjugates have the same normalized valuation. -/
theorem discreteLocalValuation_algEquiv_apply (σ : L ≃ₐ[K] L) (x : L) :
    discreteLocalValuation L (σ x) = discreteLocalValuation L x := by
  have h := GaloisCohomology.Local.valuation_algEquiv_apply K L σ x
  apply le_antisymm
  · exact (Valuation.vle_iff_le (discreteLocalValuation L)).1
      ((Valuation.vle_iff_le (valuation L)).2 h.le)
  · exact (Valuation.vle_iff_le (discreteLocalValuation L)).1
      ((Valuation.vle_iff_le (valuation L)).2 h.ge)

/-- The image in `L` of the norm of `x` has `[L : K]` times the normalized order of `x`. -/
theorem normalizedUnitOrder_algebraMap_norm [IsGalois K L] (x : Lˣ) :
    normalizedUnitOrder L
        (.ofMul (Units.map (algebraMap K L) (Units.map (Algebra.norm K : L →* K) x))) =
      Module.finrank K L * normalizedUnitOrder L (.ofMul x) := by
  apply neg_injective
  apply WithZero.exp_injective
  rw [← discreteLocalValuation_of_unit]
  have hval : ((Units.map (algebraMap K L) (Units.map (Algebra.norm K : L →* K) x) : Lˣ) : L) =
      algebraMap K L (Algebra.norm K (x : L)) := rfl
  rw [hval, Algebra.norm_eq_prod_automorphisms, map_prod]
  simp_rw [discreteLocalValuation_algEquiv_apply]
  rw [Finset.prod_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    IsGalois.card_aut_eq_finrank, discreteLocalValuation_of_unit, ← WithZero.exp_nsmul,
    nsmul_eq_mul, mul_neg]

/-- **Orders of norms.** For a finite Galois extension `L/K` with ramification factor `e`,
`e · v_K(N_{L/K} x) = [L : K] · v_L(x)` for every `x ∈ Lˣ`. -/
theorem localRamificationFactor_mul_normalizedUnitOrder_norm [IsGalois K L] (x : Lˣ) :
    (localRamificationFactor K L : ℤ) *
        normalizedUnitOrder K (.ofMul (Units.map (Algebra.norm K : L →* K) x)) =
      Module.finrank K L * normalizedUnitOrder L (.ofMul x) := by
  rw [← normalizedUnitOrder_map, normalizedUnitOrder_algebraMap_norm]

omit [FiniteDimensional K L] in
/-- The residue field of `L` has the characteristic of the residue field of `K`. -/
theorem natCast_residueField_eq_zero {p : ℕ} (hp : (p : 𝓀[K]) = 0) : (p : 𝓀[L]) = 0 := by
  rw [← map_natCast (algebraMap 𝓀[K] 𝓀[L]) p, hp, map_zero]

section Quadratic

variable [Algebra.IsQuadraticExtension K L] [Algebra.IsSeparable K L]

/-- For a separable quadratic extension, `e · v_K(N x) = 2 v_L(x)`. -/
theorem localRamificationFactor_mul_normalizedUnitOrder_norm_quadratic (x : Lˣ) :
    (localRamificationFactor K L : ℤ) *
        normalizedUnitOrder K (.ofMul (Units.map (Algebra.norm K : L →* K) x)) =
      2 * normalizedUnitOrder L (.ofMul x) := by
  rw [localRamificationFactor_mul_normalizedUnitOrder_norm,
    Algebra.IsQuadraticExtension.finrank_eq_two]
  rfl

/-- For a separable quadratic extension, `x` is a unit of `𝒪[L]` if and only if its norm is a
unit of `𝒪[K]`. -/
theorem normalizedUnitOrder_norm_eq_zero_iff (x : Lˣ) :
    normalizedUnitOrder K (.ofMul (Units.map (Algebra.norm K : L →* K) x)) = 0 ↔
      normalizedUnitOrder L (.ofMul x) = 0 := by
  have h := localRamificationFactor_mul_normalizedUnitOrder_norm_quadratic (K := K) x
  have he : (localRamificationFactor K L : ℤ) ≠ 0 :=
    Int.natCast_ne_zero.2 (localRamificationFactor_pos K L).ne'
  constructor
  · intro h0
    rw [h0, mul_zero] at h
    omega
  · intro h0
    rw [h0, mul_zero] at h
    exact (mul_eq_zero.1 h).resolve_left he

/-- The ramification factor of a separable quadratic extension divides `2`. -/
theorem localRamificationFactor_dvd_two : localRamificationFactor K L ∣ 2 := by
  have h := localRamificationFactor_mul_normalizedUnitOrder_norm_quadratic (K := K)
    (localUniformizer L)
  rw [normalizedUnitOrder_localUniformizer, mul_one] at h
  exact Int.natCast_dvd_natCast.1 ⟨_, h.symm⟩

/-- **Unramified quadratic extensions.** If `v_K(N z)` is even for every `z ∈ Lˣ`, the
ramification factor is `1`. -/
theorem localRamificationFactor_eq_one_of_even
    (h : ∀ z : Lˣ, Even (normalizedUnitOrder K (.ofMul (Units.map (Algebra.norm K : L →* K) z)))) :
    localRamificationFactor K L = 1 := by
  have h2 := localRamificationFactor_mul_normalizedUnitOrder_norm_quadratic (K := K)
    (localUniformizer L)
  rw [normalizedUnitOrder_localUniformizer, mul_one] at h2
  obtain ⟨k, hk⟩ := h (localUniformizer L)
  rw [hk] at h2
  have h1 : (localRamificationFactor K L : ℤ) * k = 1 := by linarith
  exact_mod_cast Int.eq_one_of_mul_eq_one_right (Int.natCast_nonneg _) h1

/-- **Ramified quadratic extensions.** If `v_K(N z)` is odd for some `z ∈ Lˣ`, the
ramification factor is `2`. -/
theorem localRamificationFactor_eq_two_of_odd
    (h : ∃ z : Lˣ, Odd (normalizedUnitOrder K (.ofMul (Units.map (Algebra.norm K : L →* K) z)))) :
    localRamificationFactor K L = 2 := by
  obtain ⟨z, hz⟩ := h
  have hz2 := localRamificationFactor_mul_normalizedUnitOrder_norm_quadratic (K := K) z
  have hle := Nat.le_of_dvd two_pos (localRamificationFactor_dvd_two (K := K) (L := L))
  have hpos := localRamificationFactor_pos K L
  rcases (show localRamificationFactor K L = 1 ∨ localRamificationFactor K L = 2 by omega) with
    h1 | h1
  · rw [h1, Nat.cast_one, one_mul] at hz2
    rw [hz2] at hz
    exact absurd hz (Int.not_odd_iff_even.2 (even_two_mul _))
  · exact h1

variable (hcont : Continuous (algebraMap K L))
include hcont

/-- If `v_K(N z)` is even for every `z ∈ Lˣ`, then `#𝓀[L] = #𝓀[K]²`. -/
theorem card_residueField_of_even
    (h : ∀ z : Lˣ, Even (normalizedUnitOrder K (.ofMul (Units.map (Algebra.norm K : L →* K) z)))) :
    Nat.card 𝓀[L] = Nat.card 𝓀[K] ^ 2 := by
  have hd := localRamificationFactor_mul_residueDegree K L hcont
  rw [localRamificationFactor_eq_one_of_even h, Algebra.IsQuadraticExtension.finrank_eq_two,
    one_mul] at hd
  rw [localResidue_card K L, hd]

/-- If `v_K(N z)` is odd for some `z ∈ Lˣ`, then `#𝓀[L] = #𝓀[K]`. -/
theorem card_residueField_of_odd
    (h : ∃ z : Lˣ, Odd (normalizedUnitOrder K (.ofMul (Units.map (Algebra.norm K : L →* K) z)))) :
    Nat.card 𝓀[L] = Nat.card 𝓀[K] := by
  have hd := localRamificationFactor_mul_residueDegree K L hcont
  rw [localRamificationFactor_eq_two_of_odd h, Algebra.IsQuadraticExtension.finrank_eq_two] at hd
  rw [localResidue_card K L, show localResidueDegree K L = 1 by omega, pow_one]

end Quadratic

end Langlands.ClassFieldTheory.Local
