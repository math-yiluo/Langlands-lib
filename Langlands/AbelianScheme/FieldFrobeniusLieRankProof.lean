import Langlands.AbelianScheme.FieldFrobeniusLieRankStatement
import Langlands.AbelianScheme.FrobeniusPrimePart
import Langlands.AbelianScheme.LieProjectorBound

/-! # Frobenius valuations from ranks of Lie projectors -/

open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain

namespace Langlands.AbelianScheme

open FrobeniusLieRank

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 150000

/-- The order of Frobenius at a prime above the characteristic is determined
by the rank of the corresponding projector on Lie sections. -/
theorem fieldFrobeniusLieRank : FieldFrobeniusLieRankStatement := by
  intro L _ _ p _ k _ _ _ g A α hn hg π hπ w hw x hx hs
  let := Fintype.ofFinite k
  obtain ⟨r, _, hr⟩ := FiniteField.card k p
  have hq : Nat.card k = p ^ (r : ℕ) := (Nat.card_eq_fintype_card).trans hr
  have hnorm := frobenius_norm α hn hg hπ
  have hπ0 : π ≠ 0 := by
    intro h
    rw [h, Ideal.span_singleton_eq_bot.mpr rfl, Ideal.absNorm_bot] at hnorm
    exact (pow_pos Nat.card_pos g).ne hnorm
  have hdiv : ∃ t : ℕ, π ∣ (p : 𝓞 L) ^ t := by
    have h := Ideal.absNorm_mem (Ideal.span {π})
    rw [hnorm, hq, ← pow_mul, Nat.cast_pow, Ideal.mem_span_singleton] at h
    exact ⟨_, h⟩
  obtain ⟨n,a,b,hn0,hab,ha,hb,hprime⟩ := split_prime_part hw hπ0 hdiv hx hs
  have hab0 : a * b ≠ 0 := hab ▸ pow_ne_zero n hπ0
  have he := lie_idempotent α hx
  have he' : IsIdempotentElem (lieAction α (1-x)) := by
    rw [map_sub, map_one]
    exact he.one_sub
  have ha' := projector_bound α hn hg hπ (left_ne_zero_of_mul hab0) (n := n) ⟨b,hab⟩ ha he
  have hb' := projector_bound α hn hg hπ (right_ne_zero_of_mul hab0) (n := n)
    ⟨a, hab.trans (mul_comm a b)⟩ (x := 1-x) (by rwa [sub_sub_cancel]) he'
  refine valuation_of_prime_part hw hπ0 hn0 hq hprime
    (d := Module.finrank Γ(Spec (.of k), ⊤) (LinearMap.range (lieAction α x)))
    (le_antisymm ha' ?_)
  by_contra! hlt
  have h := mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hlt hb' (Nat.zero_le _)
    (pow_pos (pow_pos Nat.card_pos n) _)
  rw [← map_mul, Ideal.span_singleton_mul_span_singleton, ← hab,
    ← Ideal.span_singleton_pow, map_pow, hnorm, ← pow_add, complementary_ranks α hg he,
    ← pow_mul, ← pow_mul, Nat.mul_comm g n] at h
  exact lt_irrefl _ h

end Langlands.AbelianScheme
