import Langlands.Ngo.Counting.ScalarFrobenius
import Mathlib.RingTheory.FiniteStability
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian

/-! # Geometric components and twisted Frobenius -/

noncomputable section
set_option autoImplicit false

open Function TensorProduct

namespace Langlands.Ngo.Counting

universe u v

variable (k : Type u) [Field k] [Fintype k] (Ω : Type u) [Field Ω] [Algebra k Ω]
  [Algebra.IsAlgebraic k Ω] (A : Type v) [CommRing A] [Algebra k A]

omit [Fintype k] in
private theorem comap_minimal {B : Type*} [CommRing B] [Algebra k B]
    (e : B ≃ₐ[k] B) {P : Ideal B} (hP : P ∈ minimalPrimes B) :
    P.comap e.toAlgHom.toRingHom ∈ minimalPrimes B := by
  have h := Ideal.minimalPrimes_comap_of_surjective (f := e.toAlgHom.toRingHom)
    (I := ⊥) e.surjective hP
  rw [Ideal.comap_bot_of_injective e.toAlgHom.toRingHom e.injective] at h
  exact h

/-- Some minimal prime has all the minimal primes as its positive Frobenius translates. -/
theorem exists_scalarFrob_orbit [IsAlgClosed Ω] [IsDomain A] [Algebra.FiniteType k A] :
    ∃ P ∈ minimalPrimes (Ω ⊗[k] A), ∀ Q ∈ minimalPrimes (Ω ⊗[k] A),
      ∃ n : ℕ, 0 < n ∧ P.comap (scalarFrob k Ω A ^ n).toAlgHom.toRingHom = Q := by
  classical
  let ι : A →+* Ω ⊗[k] A := (Algebra.TensorProduct.includeRight (R := k)).toRingHom
  have hi : Injective ι := Algebra.TensorProduct.includeRight_injective
    (algebraMap k Ω).injective
  have hb : (⊥ : Ideal A) ∈ (Ideal.comap ι ⊥).minimalPrimes := by
    rw [Ideal.comap_bot_of_injective _ hi, Ideal.minimalPrimes_eq_subsingleton_self]
    exact Set.mem_singleton _
  obtain ⟨P, hP, hp⟩ := Ideal.exists_minimalPrimes_comap_eq ι _ hb
  let σ := scalarFrob k Ω A
  let S := Set.range fun m : ℕ => P.comap (σ ^ (m+1)).toAlgHom.toRingHom
  have hsub : S ⊆ minimalPrimes (Ω ⊗[k] A) := by
    rintro _ ⟨m, rfl⟩
    exact comap_minimal k _ hP
  have hs : ∀ x ∈ sInf S, σ x ∈ sInf S := by
    intro x hx
    apply Ideal.mem_sInf.mpr
    rintro _ ⟨m, rfl⟩
    have hm := Ideal.mem_sInf.mp hx (show P.comap (σ ^ (m+1+1)).toAlgHom.toRingHom ∈ S from ⟨m+1, rfl⟩)
    change (σ ^ (m+1+1)) x ∈ P at hm
    rw [pow_succ, AlgEquiv.mul_apply] at hm
    exact hm
  have hz : sInf S = ⊥ := by
    by_contra hne
    obtain ⟨y, hy, hm⟩ := exists_tmul_mem_of_stable k _ hne hs
    have hy' := Ideal.mem_sInf.mp hm (show P.comap (σ ^ (0+1)).toAlgHom.toRingHom ∈ S from ⟨0, rfl⟩)
    change (scalarFrob k Ω A ^ (0+1)) ((1 : Ω) ⊗ₜ[k] y) ∈ P at hy'
    rw [scalarFrob_pow_tmul, one_pow] at hy'
    apply hy
    rw [← Ideal.mem_bot, ← hp]
    exact hy'
  have : IsNoetherianRing (Ω ⊗[k] A) := Algebra.FiniteType.isNoetherianRing Ω _
  have hf := (minimalPrimes.finite_of_isNoetherianRing _).subset hsub
  refine ⟨P, hP, fun Q hQ => ?_⟩
  have hle : hf.toFinset.inf id ≤ Q := by
    rw [Finset.inf_id_eq_sInf, hf.coe_toFinset, hz]
    exact bot_le
  obtain ⟨J, hJ, hj⟩ := (IsMinimalPrime.isPrime hQ).inf_le'.mp hle
  have hjs := hf.mem_toFinset.mp hJ
  have heq : J = Q := le_antisymm hj (hQ.2 (hsub hjs).1 hj)
  obtain ⟨m, rfl⟩ := hjs
  exact ⟨m+1, Nat.succ_pos _, heq⟩

variable {A}

/-- Act on the coordinate algebra by `r` and on scalars by the `n`-th power
of arithmetic Frobenius. -/
def twistedFrob (r : A ≃ₐ[k] A) (n : ℕ) : (Ω ⊗[k] A) ≃ₐ[k] (Ω ⊗[k] A) :=
  (scalarFrob k Ω A ^ n) * Algebra.TensorProduct.congr (.refl : Ω ≃ₐ[k] Ω) r

@[simp] theorem twistedFrob_tmul (r : A ≃ₐ[k] A) (n : ℕ) (a : Ω) (x : A) :
    twistedFrob k Ω r n (a ⊗ₜ[k] x) = (a ^ (Fintype.card k ^ n)) ⊗ₜ[k] r x :=
  scalarFrob_pow_tmul k a (r x) n

theorem twistedFrob_pow_tmul (r : A ≃ₐ[k] A) (n m : ℕ) (a : Ω) (x : A) :
    (twistedFrob k Ω r n ^ m) (a ⊗ₜ[k] x) =
      (a ^ (Fintype.card k ^ (n * m))) ⊗ₜ[k] (r ^ m) x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', AlgEquiv.mul_apply, ih, twistedFrob_tmul, ← pow_mul,
      ← pow_add, ← Nat.mul_succ, pow_succ' r, AlgEquiv.mul_apply]

/-- Twisting by an automorphism of finite order preserves local periodicity. -/
theorem twistedFrob_periodic (r : A ≃ₐ[k] A) {d : ℕ} (hd : 0 < d) (hr : r ^ d = 1)
    (n : ℕ) (z : Ω ⊗[k] A) : ∃ m : ℕ, 0 < m ∧ (twistedFrob k Ω r n ^ m) z = z := by
  induction z using TensorProduct.inductionOn with
  | tmul a x =>
    obtain ⟨m, hm, ha⟩ := exists_scalar_period k a
    refine ⟨m * d, Nat.mul_pos hm hd, ?_⟩
    have ha' : a ^ (Fintype.card k ^ (n * (m * d))) = a := by
      have hf : IsPeriodicPt (FiniteField.frobeniusAlgEquivOfAlgebraic k Ω) m a := by
        rw [IsPeriodicPt, IsFixedPt, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate]
        exact ha
      have hv := (hf.mul_const d).const_mul n
      rw [IsPeriodicPt, IsFixedPt, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate] at hv
      exact hv
    rw [twistedFrob_pow_tmul, ha', mul_comm m d, pow_mul, hr, one_pow, AlgEquiv.one_apply]
  | add x y hx hy =>
    obtain ⟨m, hm, hx⟩ := hx
    obtain ⟨l, hl, hy⟩ := hy
    refine ⟨m*l, Nat.mul_pos hm hl, ?_⟩
    rw [AlgEquiv.coe_pow] at hx hy
    rw [map_add, AlgEquiv.coe_pow]
    exact congrArg₂ (· + ·)
      ((show IsPeriodicPt (twistedFrob k Ω r n) m x from hx).mul_const l)
      ((show IsPeriodicPt (twistedFrob k Ω r n) l y from hy).const_mul m)

/-- Some positive degree of the twist stabilizes a geometric component. -/
theorem exists_twisted_component [IsAlgClosed Ω] [IsDomain A] [Algebra.FiniteType k A]
    (r : A ≃ₐ[k] A) : ∃ (n : ℕ), 0 < n ∧ ∃ P ∈ minimalPrimes (Ω ⊗[k] A),
      P.comap (twistedFrob k Ω r n).toAlgHom.toRingHom = P := by
  let R := Algebra.TensorProduct.congr (.refl : Ω ≃ₐ[k] Ω) r
  obtain ⟨P, hP, horb⟩ := exists_scalarFrob_orbit k Ω A
  obtain ⟨n, hn, he⟩ := horb _ (comap_minimal k R.symm hP)
  refine ⟨n, hn, P, hP, ?_⟩
  ext x
  change R x ∈ P.comap (scalarFrob k Ω A ^ n).toAlgHom.toRingHom ↔ x ∈ P
  rw [he]
  change R.symm (R x) ∈ P ↔ x ∈ P
  rw [R.symm_apply_apply]

end Langlands.Ngo.Counting
