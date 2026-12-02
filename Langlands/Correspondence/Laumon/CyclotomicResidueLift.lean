import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.IntegralMonodromyMatrices
import WeilConjectures.Mathlib.Analysis.Normed.Field.Basic

/-!
# Reducing roots of unity of order prime to `ℓ`

Let `ℓ` be a prime, `n > 0` an integer prime to `ℓ` and `Λ` a field of characteristic `ℓ`. This
module constructs a finite extension `E` of `ℚ_ℓ` inside `ℚ̄_ℓ = PadicAlgCl ℓ`, an `n`-th root of
unity `ω` in its ring of integers `𝒪_E`, a finite extension `L` of `Λ` and a ring homomorphism
`φ : 𝒪_E → L` such that `φ ω` is a primitive `n`-th root of unity of `L`
(`CyclotomicResidueLift.exists_isPrimitiveRoot`). Every character of a group of order `n` with
values in `L^×` then lifts along `φ` to a character with values in `𝒪_E^×`
(`CyclotomicResidueLift.exists_lift`).

These are the familiar facts that reduction modulo the maximal ideal of `𝒪_E` maps the `n`-th
roots of unity of `𝒪_E` injectively to the residue field when `ℓ ∤ n`, and that the residue field
of a finite extension of `ℚ_ℓ` is finite and embeds in an algebraic closure of `Λ`.
-/

noncomputable section

universe u v w

open Polynomial

namespace Langlands.Henniart.Laumon

namespace CyclotomicResidueLift

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- A ring homomorphism `φ` from a domain `O` to a field in which `n ≠ 0` maps a primitive
`n`-th root of unity `ω` to a primitive `n`-th root of unity: for `0 < j < n`, `ω ^ j ≠ 1` is an
`n`-th root of unity, so `ω ^ j - 1` divides `n` in `O`, and `φ ω ^ j = 1` would give `n = 0` in
the field. -/
lemma isPrimitiveRoot_map {O L : Type*} [CommRing O] [IsDomain O] [Field L] (φ : O →+* L)
    {ω : O} {n : ℕ} (hω : IsPrimitiveRoot ω n) (hn0 : 0 < n) (hn : (n : L) ≠ 0) :
    IsPrimitiveRoot (φ ω) n := by
  refine IsPrimitiveRoot.mk_of_lt _ hn0 (by rw [← map_pow, hω.pow_eq_one, map_one]) ?_
  intro j hj hjn h
  have hpow : (ω ^ j) ^ n = 1 := by rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
  obtain ⟨c, hc⟩ := sub_one_dvd_natCast_of_pow_eq_one hpow (hω.pow_ne_one_of_pos_of_lt hj.ne' hjn)
  have := congrArg φ hc
  rw [map_natCast, map_mul, map_sub, map_pow, h, map_one, sub_self, zero_mul] at this
  exact hn this

/-- **Primitive roots of unity of order prime to `ℓ` reduce to primitive roots of unity.** For
`0 < n` prime to `ℓ` and a field `Λ` of characteristic `ℓ`, there are a finite extension `L`
of `Λ` (inside an algebraic closure), a finite extension `E` of `ℚ_ℓ` inside `ℚ̄_ℓ`, a ring
homomorphism `φ : 𝒪_E → L` and an `n`-th root of unity `ω ∈ 𝒪_E` whose image `φ ω` is a
primitive `n`-th root of unity of `L`.

One takes `E = ℚ_ℓ(ω)` for a primitive `n`-th root of unity `ω` of `ℚ̄_ℓ`, `φ` the reduction
`𝒪_E → 𝒪_E/𝔪_E` followed by an embedding of the finite residue field into the algebraic
closure of `Λ`, and `L` the subfield generated over `Λ` by its image. -/
theorem exists_isPrimitiveRoot (n : ℕ) (hn : ¬ ℓ ∣ n) (hn0 : 0 < n)
    (Λ : Type w) [Field Λ] [CharP Λ ℓ] :
    ∃ (L : IntermediateField Λ (AlgebraicClosure Λ)) (_ : FiniteDimensional Λ L)
      (E : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)) (_ : FiniteDimensional ℚ_[ℓ] E)
      (φ : PadicAlgCl.integers ℓ E →+* L) (ω : PadicAlgCl.integers ℓ E),
      ω ^ n = 1 ∧ IsPrimitiveRoot (φ ω) n := by
  classical
  have : NeZero n := ⟨hn0.ne'⟩
  obtain ⟨ω₀, hω₀⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (PadicAlgCl ℓ) n
  let E := IntermediateField.adjoin ℚ_[ℓ] {ω₀}
  have hE : FiniteDimensional ℚ_[ℓ] E :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral ω₀)
  let ω₁ : E := ⟨ω₀, IntermediateField.mem_adjoin_simple_self ℚ_[ℓ] ω₀⟩
  have hmem : ω₁ ∈ PadicAlgCl.integers ℓ E := by
    rw [PadicAlgCl.mem_integers_iff]
    have h := _root_.norm_eq_one_of_pow_eq_one hω₀.pow_eq_one hn0.ne'
    change ‖ω₀‖₊ ≤ 1
    rw [← NNReal.coe_le_coe, coe_nnnorm, h, NNReal.coe_one]
  let ω : PadicAlgCl.integers ℓ E := ⟨ω₁, hmem⟩
  have hω : IsPrimitiveRoot ω n :=
    IsPrimitiveRoot.of_map_of_injective (f := IntegralMatrices.integersMap ℓ E) hω₀
      (IntegralMatrices.integersMap_injective ℓ E)
  let κ := IsLocalRing.ResidueField (PadicAlgCl.integers ℓ E)
  have : CharP κ ℓ := ringChar.of_eq (IntegralMatrices.ringChar_residueField ℓ E)
  let : Algebra (ZMod ℓ) κ := ZMod.algebra κ ℓ
  let : Algebra (ZMod ℓ) (AlgebraicClosure Λ) := ZMod.algebra (AlgebraicClosure Λ) ℓ
  have : Module.Finite (ZMod ℓ) κ := Module.Finite.of_finite
  have : Algebra.IsAlgebraic (ZMod ℓ) κ := Algebra.IsAlgebraic.of_finite (ZMod ℓ) κ
  let ι : κ →ₐ[ZMod ℓ] AlgebraicClosure Λ := IsAlgClosed.lift
  let L := IntermediateField.adjoin Λ (Set.range ι)
  have : Finite (Set.range ι) := Set.finite_range ι
  have hL : FiniteDimensional Λ L :=
    IntermediateField.finiteDimensional_adjoin fun x _ ↦ Algebra.IsIntegral.isIntegral x
  let ι' : κ →+* L := ι.toRingHom.codRestrict L.toSubfield
    (fun x ↦ IntermediateField.subset_adjoin Λ _ ⟨x, rfl⟩)
  let φ : PadicAlgCl.integers ℓ E →+* L := ι'.comp (IsLocalRing.residue _)
  have : CharP L ℓ := charP_of_injective_algebraMap (algebraMap Λ L).injective ℓ
  have hnL : (n : L) ≠ 0 := fun h ↦ hn ((CharP.cast_eq_zero_iff L ℓ n).1 h)
  exact ⟨L, hL, E, hE, φ, ω, hω.pow_eq_one, isPrimitiveRoot_map φ hω hn0 hnL⟩

/-- **Lifting characters along a reduction of roots of unity.** Let `φ : O → L` be a ring
homomorphism to a field and `ω ∈ O` with `ω ^ n = 1` such that `φ ω` is a primitive `n`-th root
of unity. Every character `χ` of a finite group `Q` of order `n` with values in `L` lifts to a
character `a` of `Q` with values in the units of `O`, with `φ ∘ a = χ`. -/
theorem exists_lift {O : Type*} [CommRing O] {L : Type*} [Field L] (φ : O →+* L) {ω : O}
    {n : ℕ} (hn0 : 0 < n) (hω : ω ^ n = 1) (hφω : IsPrimitiveRoot (φ ω) n) {Q : Type*}
    [Group Q] [Finite Q] (hQ : Nat.card Q = n) (χ : Q →* Lˣ) :
    ∃ a : Q →* Oˣ, ∀ q, φ (a q) = χ q := by
  have : NeZero n := ⟨hn0.ne'⟩
  let u : Oˣ := Units.ofPowEqOne ω n hω hn0.ne'
  have hu : (u : O) = ω := rfl
  have hχ (q : Q) : ((χ q : Lˣ) : L) ^ n = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, ← hQ, pow_card_eq_one', map_one, Units.val_one]
  choose e he using fun q ↦ hφω.eq_pow_of_pow_eq_one (hχ q)
  have huo : orderOf u ∣ n := orderOf_dvd_of_pow_eq_one (Units.ext (by
    rw [Units.val_pow_eq_pow_val, hu, hω, Units.val_one]))
  have hmod (a b : ℕ) (h : (φ ω) ^ a = (φ ω) ^ b) : a ≡ b [MOD n] := by
    have hr (c : ℕ) : (φ ω) ^ c = (φ ω) ^ (c % n) := by
      conv_lhs => rw [← Nat.mod_add_div c n, pow_add, pow_mul, hφω.pow_eq_one, one_pow, mul_one]
    exact hφω.pow_inj (Nat.mod_lt _ hn0) (Nat.mod_lt _ hn0) (by rw [← hr, ← hr, h])
  have key (q q' : Q) (i : ℕ) (h : (φ ω) ^ i = χ q * χ q') : u ^ e (q * q') = u ^ i := by
    rw [pow_eq_pow_iff_modEq]
    refine Nat.ModEq.of_dvd huo (hmod _ _ ?_)
    rw [(he _).2, map_mul, Units.val_mul, h]
  refine ⟨{ toFun := fun q ↦ u ^ e q
            map_one' := ?_
            map_mul' := fun q q' ↦ ?_ }, fun q ↦ ?_⟩
  · have h := key 1 1 0 (by rw [pow_zero, map_one, Units.val_one, mul_one])
    rwa [mul_one, pow_zero] at h
  · rw [← pow_add]
    exact key q q' _ (by rw [pow_add, (he q).2, (he q').2])
  · change φ ((u ^ e q : Oˣ) : O) = _
    rw [Units.val_pow_eq_pow_val, hu, map_pow, (he q).2]

end CyclotomicResidueLift

end Langlands.Henniart.Laumon
