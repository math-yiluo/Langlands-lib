import Langlands.BushnellKutzko.AdditiveDualityProof
import Langlands.BushnellKutzko.SimpleCharacters
import Langlands.HarmonicAnalysis.PadicAdditiveCharacterSelfDuality

/-! # Unit comparison for the additive characters of Bushnell–Kutzko -/

noncomputable section

open ValuativeRel IsLocalRing
open Langlands.HarmonicAnalysis.AdditiveSelfDuality (quotientAddChar)

namespace Langlands.BushnellKutzko

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private theorem mem_pow_iff_fraction_annihilates {π : 𝒪[F]} (hπ : Irreducible π)
    {ψ : AddChar F ℂ} (hψ : IsBKAdditiveCharacter ψ) (j : ℕ) (a : 𝒪[F]) :
    a ∈ 𝓂[F] ^ (j + 1) ↔ ∀ x : 𝒪[F], ψ ((a : F) * (x : F) / (π : F) ^ j) = 1 := by
  have hp : (π : F) ≠ 0 := fun h => hπ.ne_zero (Subtype.ext h)
  simp only [mul_comm (a : F), mul_div_assoc]
  rw [← mem_maximalIdealInField_iff_annihilates_integers ψ hψ.1 hψ.2]
  rw [hπ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨b, rfl⟩
    refine ⟨π * b, ?_, ?_⟩
    · change π * b ∈ 𝓂[F]
      rw [hπ.maximalIdeal_eq, Ideal.mem_span_singleton]
      exact dvd_mul_right π b
    · change (π : F) * (b : F) = (π : F) ^ (j + 1) * (b : F) / (π : F) ^ j
      symm
      apply (div_eq_iff (pow_ne_zero _ hp)).2
      rw [pow_succ']
      ring
  · rintro ⟨b, hb, hab⟩
    change b ∈ 𝓂[F] at hb
    rw [hπ.maximalIdeal_eq, Ideal.mem_span_singleton] at hb
    obtain ⟨c, rfl⟩ := hb
    refine ⟨c, Subtype.ext ?_⟩
    change (a : F) = (π : F) ^ (j + 1) * (c : F)
    have hb' : (a : F) / (π : F) ^ j = (π : F) * (c : F) := hab.symm
    rw [div_eq_iff (pow_ne_zero _ hp)] at hb'
    rw [hb', pow_succ]
    ring

set_option maxHeartbeats 600000 in
private theorem exists_fraction_agreement {π : 𝒪[F]} (hπ : Irreducible π)
    {ψ χ : AddChar F ℂ} (hψ : IsBKAdditiveCharacter ψ) (hχ : IsBKAdditiveCharacter χ)
    (j : ℕ) : ∃ a : 𝒪[F], ∀ x : 𝒪[F], χ ((x : F) / (π : F) ^ j) =
      ψ ((a : F) * (x : F) / (π : F) ^ j) := by
  let I : Ideal 𝒪[F] := 𝓂[F] ^ (j + 1)
  let Q := 𝒪[F] ⧸ I.toAddSubgroup
  have : Finite Q := Ideal.finite_quotient_pow (IsNoetherian.noetherian 𝓂[F]) (j + 1)
  let : Fintype Q := Fintype.ofFinite Q
  let char (ξ : AddChar F ℂ) (a : 𝒪[F]) : AddChar 𝒪[F] ℂ :=
    (ξ.mulShift ((a : F) / (π : F) ^ j)).compAddMonoidHom
      (algebraMap 𝒪[F] F).toAddMonoidHom
  have hchar (ξ : AddChar F ℂ) (a x : 𝒪[F]) :
      char ξ a x = ξ ((a : F) * (x : F) / (π : F) ^ j) := by
    change ξ ((a : F) / (π : F) ^ j * (x : F)) = _
    rw [div_mul_eq_mul_div]
  have htriv (ξ : AddChar F ℂ) (hξ : IsBKAdditiveCharacter ξ) (a x : 𝒪[F])
      (hx : x ∈ I) : char ξ a x = 1 := by
    rw [hchar, mul_comm (a : F)]
    exact (mem_pow_iff_fraction_annihilates hπ hξ j x).mp hx a
  let pairing : 𝒪[F] →+ AddChar Q ℂ :=
    { toFun := fun a => quotientAddChar I.toAddSubgroup (char ψ a) (htriv ψ hψ a)
      map_zero' := by
        ext q : 1
        obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
        change char ψ 0 x = 1
        rw [hchar]
        simp
      map_add' := by
        intro a b
        ext q : 1
        obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
        change char ψ (a + b) x = char ψ a x * char ψ b x
        simp only [hchar, Subring.coe_add, add_mul, add_div, AddChar.map_add_eq_mul] }
  have hp (a x : 𝒪[F]) : pairing a (x : Q) =
      ψ ((a : F) * (x : F) / (π : F) ^ j) := hchar ψ a x
  let φ : Q →+ AddChar Q ℂ := QuotientAddGroup.lift I.toAddSubgroup pairing (by
    intro a ha
    apply AddChar.eq_zero_iff.mpr
    intro q
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    exact (hp a x).trans ((mem_pow_iff_fraction_annihilates hπ hψ j a).mp ha x))
  have hi : Function.Injective φ := by
    apply (injective_iff_map_eq_zero _).mpr
    intro q hq
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective q
    apply (QuotientAddGroup.eq_zero_iff a).mpr
    apply (mem_pow_iff_fraction_annihilates hπ hψ j a).mpr
    intro x
    exact (hp a x).symm.trans (AddChar.eq_zero_iff.mp hq (x : Q))
  have hsurj : Function.Surjective φ := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr ⟨hi, (AddChar.card_eq (α := Q)).symm⟩ |>.2
  let χQ := quotientAddChar I.toAddSubgroup (char χ 1) (htriv χ hχ 1)
  obtain ⟨q, hq⟩ := hsurj χQ
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective q
  refine ⟨a, fun x => ?_⟩
  have h := DFunLike.congr_fun hq (x : Q)
  change pairing a (x : Q) = char χ 1 x at h
  rw [hp, hchar] at h
  simpa only [Subring.coe_one, one_mul] using h.symm

private theorem fraction_agreement_iff_sub_mem {π : 𝒪[F]} (hπ : Irreducible π)
    {ψ : AddChar F ℂ} (hψ : IsBKAdditiveCharacter ψ) (j : ℕ) (a b : 𝒪[F]) :
    (∀ x : 𝒪[F], ψ ((a : F) * (x : F) / (π : F) ^ j) =
      ψ ((b : F) * (x : F) / (π : F) ^ j)) ↔ a - b ∈ 𝓂[F] ^ (j + 1) := by
  rw [mem_pow_iff_fraction_annihilates hπ hψ]
  apply forall_congr' fun x => ?_
  change _ ↔ ψ (((a : F) - (b : F)) * (x : F) / (π : F) ^ j) = 1
  have hψ0 (y : F) : ψ y ≠ 0 :=
    left_ne_zero_of_mul_eq_one (by rw [← ψ.map_add_eq_mul, add_neg_cancel, ψ.map_zero_eq_one] :
      ψ y * ψ (-y) = 1)
  rw [sub_mul, sub_div, ψ.map_sub_eq_div, div_eq_one_iff_eq (hψ0 _)]

/-- The additive characters trivial on `𝔭_F` and nontrivial on `𝔬_F` differ by a unit scalar. -/
theorem exists_integerUnit_mul_of_isBKAdditiveCharacter {ψ χ : AddChar F ℂ}
    (hψ : IsBKAdditiveCharacter ψ) (hχ : IsBKAdditiveCharacter χ) :
    ∃ a : 𝒪[F]ˣ, ∀ x : F, χ x = ψ (((a : 𝒪[F]) : F) * x) := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
  have hp : (π : F) ≠ 0 := fun h => hπ.ne_zero (Subtype.ext h)
  let S : ℕ → Set 𝒪[F] := fun j => {a | ∀ x : 𝒪[F], χ ((x : F) / (π : F) ^ j) =
    ψ ((a : F) * (x : F) / (π : F) ^ j)}
  have hne (j : ℕ) : (S j).Nonempty := exists_fraction_agreement hπ hψ hχ j
  have hsub (j : ℕ) : S (j + 1) ⊆ S j := by
    intro a ha x
    have H := ha (x * π)
    change χ ((x : F) * (π : F) / (π : F) ^ (j + 1)) =
      ψ ((a : F) * ((x : F) * (π : F)) / (π : F) ^ (j + 1)) at H
    rw [pow_succ, ← mul_assoc, mul_div_mul_right _ _ hp, mul_div_mul_right _ _ hp] at H
    exact H
  have hcl (j : ℕ) : IsClosed (S j) := by
    obtain ⟨b, hb⟩ := hne j
    have hS : S j = (fun a : 𝒪[F] => a - b) ⁻¹' (𝓂[F] ^ (j + 1) : Ideal 𝒪[F]) := by
      ext a
      change (∀ x : 𝒪[F], χ ((x : F) / (π : F) ^ j) =
        ψ ((a : F) * (x : F) / (π : F) ^ j)) ↔ a - b ∈ 𝓂[F] ^ (j + 1)
      rw [← fraction_agreement_iff_sub_mem hπ hψ]
      exact forall_congr' fun x => by rw [← hb x, eq_comm]
    rw [hS]
    exact (IsNoetherianRing.isClosed_ideal _).preimage (continuous_id.sub continuous_const)
  obtain ⟨a, ha⟩ := (hcl 0).isCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    S hsub hne hcl
  have hagree (x : F) : χ x = ψ ((a : F) * x) := by
    obtain ⟨b, c, hc, rfl⟩ := IsFractionRing.div_surjective (A := 𝒪[F]) x
    obtain ⟨j, v, rfl⟩ :=
      IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (mem_nonZeroDivisors_iff_ne_zero.mp hc) hπ
    have he : (b : F) / (((v : 𝒪[F]) : F) * (π : F) ^ j) =
        ((b * ↑v⁻¹ : 𝒪[F]) : F) / (π : F) ^ j := by
      rw [← div_div]
      change (algebraMap 𝒪[F] F b / algebraMap 𝒪[F] F v) / (π : F) ^ j =
        algebraMap 𝒪[F] F (b * ↑v⁻¹) / (π : F) ^ j
      simp only [map_mul, map_units_inv, div_eq_mul_inv]
    have H := Set.mem_iInter.mp ha j (b * ↑v⁻¹)
    change χ ((b : F) / (((v : 𝒪[F]) : F) * (π : F) ^ j)) =
      ψ ((a : F) * ((b : F) / (((v : 𝒪[F]) : F) * (π : F) ^ j)))
    rw [he, ← mul_div_assoc]
    exact H
  have hua : IsUnit a := by
    by_contra hn
    have hm : a ∈ 𝓂[F] := (mem_maximalIdeal _).mpr hn
    obtain ⟨b, hb⟩ := hχ.2
    exact hb ((hagree b).trans (hψ.1 (a * b) (Ideal.mul_mem_right b _ hm)))
  exact ⟨hua.unit, fun x => by simpa only [hua.unit_spec] using hagree x⟩

end Langlands.BushnellKutzko
