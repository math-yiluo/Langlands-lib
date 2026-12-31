import Langlands.GroupScheme.Torus.AdditiveInvariant.Extension
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.RingTheory.Algebraic.Integral

noncomputable section

universe u v
open scoped nonZeroDivisors NumberField
open NumberField
namespace Langlands.TorusInvariant

variable {R : Type u} [CommRing R] {V : Type v} [AddCommGroup V] {w : Value R V}

/-- Induction on a finite module by removing a simple quotient. -/
lemma finite_step {S : Type u} [Ring S] (M : Type u) [AddCommGroup M] [Module S M]
    [Finite M] [Nontrivial M] : ∃ P : Submodule S M,
    Nat.card P < Nat.card M ∧ IsSimpleModule S (M ⧸ P) := by
  classical
  have : Module.Finite S M := Module.Finite.of_finite
  obtain ⟨P,hP⟩ := IsCoatomic.exists_coatom (Submodule S M)
  refine ⟨P, ?_, isSimpleModule_iff_isCoatom.mpr hP⟩
  let := Fintype.ofFinite M
  let := Fintype.ofFinite P
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  apply Fintype.card_lt_of_injective_not_surjective P.subtype P.subtype_injective
  intro hs
  exact hP.1 (top_unique fun x _ => let ⟨a,ha⟩ := hs x; ha ▸ a.property)

lemma Additive.primary (h : Additive w) (m : Ideal R) [m.IsMaximal]
    (M : Type u) [AddCommGroup M] [Module R M] [Finite M]
    (kill : ∀ x ∈ m, ∃ n : ℕ, ∀ a : M, x ^ n • a = 0) :
    ∃ k : ℕ, w M = k • w (R ⧸ m) ∧ (Nontrivial M → k ≠ 0) := by
  cases subsingleton_or_nontrivial M with
  | inl hs => exact ⟨0, by rw [h.zero M, zero_smul], fun nt => (not_nontrivial_iff_subsingleton.mpr hs nt).elim⟩
  | inr ht =>
    have : Module.Finite ℤ M := Module.Finite.of_finite
    obtain ⟨P,hP,hs⟩ := finite_step (S := R) M
    obtain ⟨I,hI,⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp hs
    have hi : m ≤ I := by
      intro x hx
      obtain ⟨n,hn⟩ := kill x hx
      obtain ⟨y,hy⟩ := e.surjective 1
      obtain ⟨z,rfl⟩ := P.mkQ_surjective y
      have hz := congrArg (fun z => e (P.mkQ z)) (hn z)
      rw [map_smul, map_smul, hy, map_zero, map_zero, Algebra.smul_def, mul_one] at hz
      exact hI.isPrime.mem_of_pow_mem n (Ideal.Quotient.eq_zero_iff_mem.mp hz)
    have hmi := (inferInstance : m.IsMaximal).eq_of_le hI.ne_top hi
    subst I
    have : Finite (M ⧸ P) := Finite.of_surjective _ P.mkQ_surjective
    have : Finite (R ⧸ m) := Finite.of_surjective e e.surjective
    have : Module.Finite ℤ (R ⧸ m) := Module.Finite.of_finite
    obtain ⟨k,hk,_⟩ := h.primary m P (fun x hx => by
      obtain ⟨n,hn⟩ := kill x hx
      exact ⟨n,fun a => Subtype.ext (hn a)⟩)
    exact ⟨k+1, by rw [h.quot P, hk, h.congr e, add_smul, one_smul], fun _ => Nat.succ_ne_zero _⟩
termination_by Nat.card M

/-- A maximal ideal of a commutative order is the contraction of a prime
in the ring of integers of a number field. -/
lemma lift_maximal [Module.Finite ℤ R] [Module.Free ℤ R] (m : Ideal R) [m.IsMaximal] :
    ∃ (K : Type u) (_ : Field K) (_ : NumberField K) (f : R →+* 𝓞 K) (P : Ideal (𝓞 K)),
      P.IsMaximal ∧ P.comap f = m := by
  obtain ⟨q,hq,hqm⟩ := Ideal.exists_minimalPrimes_le (bot_le : (⊥ : Ideal R) ≤ m)
  have : q.IsPrime := hq.1.1
  let A := R ⧸ q
  have : CharZero A := by
    apply charZero_of_inj_zero
    intro n hn
    by_contra hne
    have hm : (n : R) ∈ q := Ideal.Quotient.eq_zero_iff_mem.mp ((map_natCast _ _).trans hn)
    apply notMem_nonZeroDivisors_of_mem_mem_minimalPrimes hm hq
    rw [mem_nonZeroDivisors_iff_left]
    intro x hx
    rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℤ] at hx
    exact (smul_eq_zero.mp hx).resolve_left (Int.natCast_ne_zero.mpr hne)
  have : Module.Finite ℤ A := Module.Finite.of_surjective
    q.mkQ.toAddMonoidHom.toIntLinearMap q.mkQ_surjective
  let K := FractionRing A
  let : Algebra ℤ K := Ring.toIntAlgebra K
  have : FiniteDimensional ℚ K := Module.Finite.of_isLocalization ℤ A ℤ⁰
  have : NumberField K := {}
  let g : A →ₐ[ℤ] 𝓞 K := IsIntegralClosure.lift ℤ (𝓞 K) K
  let f := g.toRingHom.comp (Ideal.Quotient.mk q)
  let := f.toAlgebra
  have : Module.Finite R (𝓞 K) := Module.Finite.of_restrictScalars_finite ℤ R _
  have hker : RingHom.ker (algebraMap R (𝓞 K)) ≤ m := by
    intro x hx
    apply hqm
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply IsFractionRing.injective A K
    rw [map_zero, ← IsIntegralClosure.algebraMap_lift ℤ (𝓞 K) K]
    change algebraMap (𝓞 K) K (f x) = _
    rw [show f x = 0 from hx, map_zero]
  obtain ⟨P,hP,hPm⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral m hker
  exact ⟨K, inferInstance, inferInstance, f, P, hP, hPm⟩

variable [Module.Finite ℤ R] [Module.Free ℤ R] [Module ℚ V]

lemma Additive.residue (h : Additive w) (m : Ideal R) [m.IsMaximal] : w (R ⧸ m) = 0 := by
  obtain ⟨K,_,_,f,P,hP,hPm⟩ := lift_maximal m
  let := f.toAlgebra
  have hn := Ring.ne_bot_of_isMaximal_of_not_isField hP (RingOfIntegers.not_isField K)
  have hp : P ∈ (Ideal (𝓞 K))⁰ := mem_nonZeroDivisors_of_ne_zero hn
  let a := ClassGroup.mk0 (⟨P,hp⟩ : (Ideal (𝓞 K))⁰)
  let n := orderOf a
  have hn' : n ≠ 0 := (orderOf_pos a).ne'
  have hpr : (P ^ n).IsPrincipal := (ClassGroup.mk0_eq_one_iff (pow_mem hp n)).mp (by
    change ClassGroup.mk0 ((⟨P,hp⟩ : (Ideal (𝓞 K))⁰) ^ n) = 1
    rw [map_pow]
    exact pow_orderOf_eq_one a)
  let J := P ^ n
  obtain ⟨x,hx⟩ := Submodule.IsPrincipal.principal J
  have hJ : J ≠ ⊥ := pow_ne_zero n hn
  have hxn : x ≠ 0 := fun he => hJ (hx.trans (Ideal.span_singleton_eq_bot.mpr he))
  have : Finite (𝓞 K ⧸ J) := Ring.HasFiniteQuotients.finiteQuotient hJ
  have ht : Nontrivial (𝓞 K ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr
    (fun hj => hP.ne_top (top_unique (hj ▸ (Ideal.pow_le_self (I := P) hn' : J ≤ P))))
  have H : w (𝓞 K ⧸ J) = 0 := by
    let i := (LinearMap.mul (𝓞 K) (𝓞 K) x).restrictScalars R
    have hseq := h i (J.mkQ.restrictScalars R) (mul_right_injective₀ hxn) (by
      intro y
      change Ideal.Quotient.mk J y = 0 ↔ ∃ z, x * z = y
      rw [Ideal.Quotient.eq_zero_iff_mem, show J = Ideal.span {x} from hx, Ideal.mem_span_singleton]
      exact exists_congr fun z => eq_comm) J.mkQ_surjective
    exact add_left_cancel (hseq.symm.trans (add_zero _).symm)
  obtain ⟨k,hk,hkn⟩ := h.primary m (𝓞 K ⧸ J) (by
    intro r hr
    have hm : f r ∈ P := show r ∈ P.comap f from hPm.symm ▸ hr
    refine ⟨n, fun z => ?_⟩
    rw [Algebra.smul_def]
    have hz : algebraMap R (𝓞 K ⧸ J) (r ^ n) = 0 := by
      change Ideal.Quotient.mk J (f (r ^ n)) = 0
      rw [map_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hm _)
    rw [hz,zero_mul])
  have he := hk.symm.trans H
  rw [← Nat.cast_smul_eq_nsmul ℚ] at he
  exact (smul_eq_zero.mp he).resolve_left (Nat.cast_ne_zero.mpr (hkn ht))

/-- Every additive invariant over a commutative ring finite free over the
integers with values in a rational vector space kills finite modules. -/
lemma Additive.commutative (h : Additive w) (M : Type u) [AddCommGroup M] [Module R M]
    [Finite M] : w M = 0 := by
  cases subsingleton_or_nontrivial M with
  | inl hs => exact h.zero M
  | inr ht =>
    have : Module.Finite ℤ M := Module.Finite.of_finite
    obtain ⟨P,hP,hs⟩ := finite_step (S := R) M
    obtain ⟨I,hI,⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp hs
    have : Module.Finite ℤ (R ⧸ I) := Module.Finite.of_surjective
      I.mkQ.toAddMonoidHom.toIntLinearMap I.mkQ_surjective
    rw [h.quot P, h.congr e, h.residue I, h.commutative P, add_zero]
termination_by Nat.card M

end Langlands.TorusInvariant
