import Langlands.RingTheory.CocentreFrobenius
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Jacobson.Radical
import Mathlib.Order.Zorn

namespace Langlands.TwistedCocentre

variable {R : Type*} [Ring R]

/-- The cocentre class of `a` vanishes modulo `I` precisely when it has a
representative in `I`. -/
theorem mk_quotient_eq_zero_iff (I : Ideal R) [I.IsTwoSided] (a : R) :
    mk id (Ideal.Quotient.mk I a) = 0 ↔ ∃ b ∈ I, mk id a = mk id b := by
  let q := Ideal.Quotient.mk I
  constructor
  · intro h
    have hl : twistedCommutatorSubgroup (R ⧸ I) id ≤
        (twistedCommutatorSubgroup R id).map q.toAddMonoidHom := by
      rw [twistedCommutatorSubgroup, AddSubgroup.closure_le]
      rintro _ ⟨x, y, rfl⟩
      obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨_, twistedCommutator_mem id u v, by simp [q]⟩
    obtain ⟨c, hc, he⟩ := hl ((mk_eq_zero_iff id).mp h)
    change q c = q a at he
    refine ⟨a - c, Ideal.Quotient.eq_zero_iff_mem.mp ?_, ?_⟩
    · change q (a - c) = 0
      rw [map_sub, he, sub_self]
    · rw [mk_sub, (mk_eq_zero_iff id).mpr hc, sub_zero]
  · rintro ⟨b, hb, he⟩
    have he' := congrArg (map id (θ' := id) (q : R →ₙ+* R ⧸ I) (fun _ => rfl)) he
    change mk id (q a) = mk id (q b) at he'
    exact he'.trans (by rw [show q b = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hb, mk_zero])

/-- No power in the sequence has zero class, but each nonzero two-sided ideal
contains a representative of at least one of the classes. -/
def IsMinimalPowerQuotient (p : ℕ) (a : R) : Prop :=
  (∀ n : ℕ, mk id (a ^ p ^ n) ≠ 0) ∧
  ∀ (I : Ideal R) [I.IsTwoSided], I ≠ ⊥ → ∃ (n : ℕ) (b : R), b ∈ I ∧ mk id (a ^ p ^ n) = mk id b

/-- A quotient minimal with respect to keeping the whole sequence nonzero. -/
theorem exists_minimalPowerQuotient (p : ℕ) {a : R} (ha : ∀ n : ℕ, mk id (a ^ p ^ n) ≠ 0) :
    ∃ (I : Ideal R) (_ : I.IsTwoSided), I ≠ ⊤ ∧ IsMinimalPowerQuotient p (Ideal.Quotient.mk I a) := by
  let S : Set (Ideal R) := {I | I.IsTwoSided ∧
    ∀ (n : ℕ) (b : R), b ∈ I → mk id (a ^ p ^ n) ≠ mk id b}
  have hb : (⊥ : Ideal R) ∈ S := by
    refine ⟨inferInstance, fun n b hb => ?_⟩
    rw [Ideal.mem_bot.mp hb, mk_zero]
    exact ha n
  have hchain : ∀ c ⊆ S, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ u ∈ S, ∀ z ∈ c, z ≤ u := by
    intro c hc hd y hy
    have hmem {z : R} := Submodule.mem_sSup_of_directed (z := z) ⟨y, hy⟩ hd.directedOn
    refine ⟨sSup c, ⟨⟨?_⟩, ?_⟩, fun _ hz => le_sSup hz⟩
    · intro x b hx
      obtain ⟨J, hJ, hxJ⟩ := hmem.mp hx
      have := (hc hJ).1
      exact hmem.mpr ⟨J, hJ, Ideal.mul_mem_right b J hxJ⟩
    · intro n b hb
      obtain ⟨J, hJ, hbJ⟩ := hmem.mp hb
      exact (hc hJ).2 n b hbJ
  obtain ⟨I, -, hI, hmax⟩ := zorn_le_nonempty₀ S hchain ⊥ hb
  have := hI.1
  refine ⟨I, this, fun he => hI.2 0 _ (by rw [he]; exact Submodule.mem_top) rfl, ?_, ?_⟩
  · intro n hn
    rw [← map_pow, mk_quotient_eq_zero_iff] at hn
    obtain ⟨b, hb, he⟩ := hn
    exact hI.2 n b hb he
  · intro J hJ hne
    let q := Ideal.Quotient.mk I
    have hle : I ≤ J.comap q := fun b hb => by
      rw [Ideal.mem_comap, show q b = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hb]
      exact J.zero_mem
    have hn : J.comap q ∉ S := by
      intro h
      apply hne
      apply eq_bot_iff.mpr
      intro x hx
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact Ideal.mem_bot.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr (hmax h hle hx))
    have hex : ∃ (n : ℕ) (b : R), b ∈ J.comap q ∧ mk id (a ^ p ^ n) = mk id b := by
      by_contra! h
      exact hn ⟨inferInstance, h⟩
    obtain ⟨n, b, hb, he⟩ := hex
    refine ⟨n, q b, hb, ?_⟩
    rw [← map_pow]
    exact congrArg (map id (θ' := id) (q : R →ₙ+* R ⧸ I) (fun _ => rfl)) he

namespace IsMinimalPowerQuotient

variable {p : ℕ} {a : R}

/-- The nonzero central multiples already suffice as representatives. -/
theorem exists_mul (h : IsMinimalPowerQuotient p a) (t : R) (ht : t ≠ 0)
    (hc : ∀ b : R, b * t = t * b) : ∃ (n : ℕ) (b : R), mk id (a ^ p ^ n) = mk id (t * b) := by
  have : (Ideal.span {t}).IsTwoSided := by
    constructor
    intro x b hx
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    exact Ideal.mem_span_singleton'.mpr ⟨y * b, by rw [mul_assoc, hc b, mul_assoc]⟩
  obtain ⟨n, x, hx, he⟩ := h.2 (Ideal.span {t}) (mt Ideal.span_singleton_eq_bot.mp ht)
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp hx
  exact ⟨n, b, by rwa [← hc]⟩

/-- In prime characteristic a minimal quotient has no nonzero nil two-sided ideal. -/
theorem eq_bot_of_nil [hp : Fact p.Prime] [CharP R p] (h : IsMinimalPowerQuotient p a)
    (I : Ideal R) [I.IsTwoSided] (hn : ∀ b ∈ I, IsNilpotent b) : I = ⊥ := by
  by_contra hne
  obtain ⟨n, b, hb, he⟩ := h.2 I hne
  obtain ⟨m, hm⟩ := hn b hb
  have hle : m ≤ p ^ m := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hp.out.two_le _)
  have he' := congrArg (frobenius p)^[m] he
  rw [iterate_frobenius_mk, iterate_frobenius_mk, ← pow_mul, ← pow_add,
    pow_eq_zero_of_le hle hm, mk_zero] at he'
  exact h.1 _ he'

end IsMinimalPowerQuotient
end Langlands.TwistedCocentre
