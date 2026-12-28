import Mathlib.NumberTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.FieldTheory.Finite.Basic

/-! # Colength and local orders of a principal ideal on an affine curve -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.PrincipalOrders
open UniqueFactorizationMonoid
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {A : Type*} [CommRing A] [IsDedekindDomain A]

/-- Multiplicity of a prime in the factorization of a nonzero principal ideal.
The count is defined on all ideals, including off the support. -/
def order (a : A) (q : Ideal A) : ℕ := (normalizedFactors (Ideal.span {a})).count q

variable {a : A} {q : Ideal A}

theorem emultiplicity_eq (ha : a ≠ 0) (hq : q.IsPrime) (hne : q ≠ ⊥) :
    emultiplicity q (Ideal.span {a}) = order a q := by
  rw [emultiplicity_eq_count_normalizedFactors ((Ideal.prime_iff_isPrime hne).mpr hq).irreducible
    (mt Ideal.span_singleton_eq_bot.mp ha), normalize_eq]
  rfl

theorem mem_pow_iff (ha : a ≠ 0) (hq : q.IsPrime) (hne : q ≠ ⊥) (n : ℕ) :
    a ∈ q ^ n ↔ n ≤ order a q := by
  rw [← Ideal.span_singleton_le_iff_mem, ← Ideal.dvd_iff_le, pow_dvd_iff_le_emultiplicity,
    emultiplicity_eq ha hq hne]
  exact_mod_cast Iff.rfl

theorem order_map {B : Type*} [CommRing B] [IsDedekindDomain B] [Algebra A B] [FaithfulSMul A B]
    {Q : Ideal B} (ha : a ≠ 0) (hQ : Q.IsPrime) (hQ0 : Q ≠ ⊥) (hq : Q.under A ≠ ⊥)
    (he : (Q.under A).ramificationIdx' Q = 1) :
    order (algebraMap A B a) Q = order a (Q.under A) := by
  have hi : Ideal.span {a} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp ha
  have ha' := (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective A B)).mpr ha
  have hp : (Q.under A).IsPrime := hQ.comap _
  have h := Ideal.IsDedekindDomain.emultiplicity_map_eq_ramificationIdx'_mul hi
    ((Ideal.prime_iff_isPrime hq).mpr hp).irreducible
    ((Ideal.prime_iff_isPrime hQ0).mpr hQ).irreducible hQ0
  rw [he, Nat.cast_one, one_mul, Ideal.map_span, Set.image_singleton, emultiplicity_eq ha' hQ hQ0,
    emultiplicity_eq ha hp hq] at h
  exact_mod_cast h

variable (k : Type*) [Field k] [Finite k] [Algebra k A] [Infinite A]

omit [Finite k] in
theorem absNorm_eq (I : Ideal A) [Finite (A ⧸ I)] :
    Ideal.absNorm I = Nat.card k ^ Module.finrank k (A ⧸ I) := by
  have : Module.Finite k (A ⧸ I) := Module.Finite.of_finite
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  exact Module.natCard_eq_pow_finrank (K := k) (V := A ⧸ I)

/-- An enumeration can include extra closed points. In particular the marked
point need not be a zero of the section. -/
theorem colength_eq_sum (ha : a ≠ 0) (l : List (Ideal A)) (hl : l.Nodup)
    (hs : ∀ q : Ideal A, q.IsMaximal → a ∈ q → q ∈ l)
    (hf : ∀ q ∈ l, Finite (A ⧸ q)) :
    Module.finrank k (A ⧸ Ideal.span {a}) =
      (l.map (fun q => Module.finrank k (A ⧸ q) * order a q)).sum := by
  let I := Ideal.span ({a} : Set A)
  have hi : I ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp ha
  have hs' : (normalizedFactors I).toFinset ⊆ l.toFinset := by
    intro q hq
    obtain ⟨hp, h⟩ := (Ideal.mem_normalizedFactors_iff hi).mp (Multiset.mem_toFinset.mp hq)
    exact List.mem_toFinset.mpr (hs q (hp.isMaximal (ne_bot_of_le_ne_bot hi h))
      (q.span_singleton_le_iff_mem.mp h))
  have hex : I = ∏ q ∈ l.toFinset, q ^ order a q :=
    (Ideal.prod_normalizedFactors_eq_self hi).symm.trans
      (Finset.prod_multiset_count_of_subset _ _ hs')
  have hc : Ideal.absNorm I = Nat.card k ^
      (l.map (fun q => Module.finrank k (A ⧸ q) * order a q)).sum := by
    rw [hex, map_prod, ← List.sum_toFinset _ hl, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun q hq => ?_
    have := hf q (List.mem_toFinset.mp hq)
    rw [map_pow, absNorm_eq k q, pow_mul]
  have hq : 1 < Nat.card k := by
    have : 0 < Nat.card k - 1 := by rw [← Nat.card_units]; exact Nat.card_pos
    omega
  have hn : Ideal.absNorm I ≠ 0 := hc.trans_ne (pow_ne_zero _ (by omega))
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply] at hn
  have : Finite (A ⧸ I) := Nat.finite_of_card_ne_zero hn
  rw [absNorm_eq k I] at hc
  exact Nat.pow_right_injective hq hc

end Langlands.Endoscopy.Weighted.PrincipalOrders
