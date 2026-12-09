import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Lifting unit norms along a complete ideal

Let `B` be a commutative ring with an involutive ring automorphism `s`, and let `I` be an
`s`-stable ideal for which `B` is `I`-adically complete. If some `t ∈ B` has `t + s(t) = 1`,
and every `s`-fixed unit is a norm `s(w) w` of a unit modulo `I`, then every `s`-fixed unit is
exactly a norm `s(w) w` of a unit. See `AdicUnitNormLifting.md`.
-/

namespace Langlands.Algebra

variable {B : Type*} [CommRing B]

/-- Every `s`-fixed unit of `B` is a norm `s(w) w` of a unit `w`. -/
def IsUnitNormSurjective (s : B ≃+* B) : Prop :=
  ∀ u : Bˣ, s u = u → ∃ w : Bˣ, (u : B) = s w * w

/-- Every `s`-fixed unit of `B` is congruent modulo `I` to a norm `s(w) w` of a unit `w`. -/
def IsUnitNormSurjectiveModulo (s : B ≃+* B) (I : Ideal B) : Prop :=
  ∀ u : Bˣ, s u = u → ∃ w : Bˣ, (u : B) - s w * w ∈ I

/-- If `τ - s(τ)` is a unit, then `t = τ (τ - s(τ))⁻¹` satisfies `t + s(t) = 1`. -/
theorem exists_add_eq_one_of_isUnit_sub (s : B ≃+* B) (hs : ∀ x, s (s x) = x) {τ : B}
    (hτ : IsUnit (τ - s τ)) : ∃ t, t + s t = 1 := by
  obtain ⟨d, hd⟩ := hτ
  refine ⟨τ * (d⁻¹ : Bˣ), ?_⟩
  have hsd : s (d : B) = -(d : B) := by rw [hd, map_sub, hs]; ring
  have hsdinv : s ((d⁻¹ : Bˣ) : B) = -((d⁻¹ : Bˣ) : B) := by
    have h1 : s (d : B) * s ((d⁻¹ : Bˣ) : B) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    rw [hsd] at h1
    calc s ((d⁻¹ : Bˣ) : B) = ((d⁻¹ : Bˣ) : B) * ((d : B) * s ((d⁻¹ : Bˣ) : B)) := by
          rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = -((d⁻¹ : Bˣ) : B) := by
          rw [show (d : B) * s ((d⁻¹ : Bˣ) : B) = -1 by linear_combination -h1]; ring
  rw [map_mul, hsdinv]
  calc τ * ((d⁻¹ : Bˣ) : B) + s τ * -((d⁻¹ : Bˣ) : B)
      = (τ - s τ) * ((d⁻¹ : Bˣ) : B) := by ring
    _ = 1 := by rw [← hd, Units.mul_inv]

section Lifting

variable (s : B ≃+* B) (I : Ideal B)

/-- An `s`-stable ideal has `s`-stable powers. -/
theorem map_mem_pow_of_map_mem (hI : ∀ x ∈ I, s x ∈ I) :
    ∀ (n : ℕ), ∀ x ∈ I ^ n, s x ∈ I ^ n := by
  intro n x hx
  have hle : I.map (s : B →+* B) ≤ I := Ideal.map_le_iff_le_comap.2 fun y hy => hI y hy
  have h : (I ^ n).map (s : B →+* B) ≤ I ^ n := by
    rw [Ideal.map_pow]; exact Ideal.pow_right_mono hle n
  exact h (Ideal.mem_map_of_mem _ hx)

/-- An approximate norm decomposition of `u` at depth `k`: a unit `w` and an `s`-fixed
`a ∈ I^k` with `u = s(w) w (1 + a)`. -/
private structure Approx (u : B) (k : ℕ) where
  w : B
  unit : IsUnit w
  a : B
  mem : a ∈ I ^ k
  fix : s a = a
  eq : u = s w * w * (1 + a)

variable {s I}

private theorem isUnit_one_add [IsAdicComplete I B] {x : B} (hx : x ∈ I) : IsUnit (1 + x) := by
  have := Ideal.mem_jacobson_bot.1 (IsAdicComplete.le_jacobson_bot I hx) 1
  simpa [add_comm] using this

private theorem isUnit_add [IsAdicComplete I B] {f e : B} (hf : IsUnit f) (he : e ∈ I) :
    IsUnit (f + e) := by
  obtain ⟨g, rfl⟩ := hf
  have h1 : IsUnit (1 + ((g⁻¹ : Bˣ) : B) * e) := isUnit_one_add (I.mul_mem_left _ he)
  have h2 : (g : B) + e = g * (1 + ((g⁻¹ : Bˣ) : B) * e) := by
    rw [mul_add, mul_one, ← mul_assoc, Units.mul_inv, one_mul]
  rw [h2]; exact g.isUnit.mul h1

/-- One correction step: from depth `k + 1` to depth `k + 2`, moving `w` by an element
of `I^(k+1)`. -/
private theorem exists_step [IsAdicComplete I B] (hs : ∀ x, s (s x) = x)
    (hI : ∀ x ∈ I, s x ∈ I) {t : B} (ht : t + s t = 1) {u : B} {k : ℕ}
    (A : Approx s I u (k + 1)) :
    ∃ A' : Approx s I u (k + 2), A'.w - A.w ∈ I ^ (k + 1) := by
  set x := t * A.a with hx
  have hxmem : x ∈ I ^ (k + 1) := (I ^ (k + 1)).mul_mem_left t A.mem
  have hxI : x ∈ I := Ideal.pow_le_self (Nat.succ_ne_zero k) hxmem
  have hsxmem : s x ∈ I ^ (k + 1) := map_mem_pow_of_map_mem s I hI _ x hxmem
  have hsxI : s x ∈ I := hI x hxI
  have htr : s x + x = A.a := by
    rw [hx, map_mul, A.fix]; linear_combination A.a * ht
  set v := (1 + s x) * (1 + x) with hv
  have hvu : IsUnit v := (isUnit_one_add hsxI).mul (isUnit_one_add hxI)
  obtain ⟨vu, hvu'⟩ := hvu
  have hsv : s v = v := by rw [hv, map_mul, map_add, map_add, map_one, hs]; ring
  have hsvinv : s ((vu⁻¹ : Bˣ) : B) = ((vu⁻¹ : Bˣ) : B) := by
    have h1 : s (vu : B) * s ((vu⁻¹ : Bˣ) : B) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    rw [hvu', hsv, ← hvu'] at h1
    calc s ((vu⁻¹ : Bˣ) : B) = ((vu⁻¹ : Bˣ) : B) * ((vu : B) * s ((vu⁻¹ : Bˣ) : B)) := by
          rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = ((vu⁻¹ : Bˣ) : B) := by rw [h1, mul_one]
  set a' := ((vu⁻¹ : Bˣ) : B) * (1 + A.a) - 1 with ha'
  have hdiff : 1 + A.a - v = -(s x * x) := by rw [hv, ← htr]; ring
  have ha'eq : a' = ((vu⁻¹ : Bˣ) : B) * (1 + A.a - v) := by
    rw [ha', mul_sub, ← hvu', Units.inv_mul]
  have hsxx : s x * x ∈ I ^ (k + 2) := by
    have : s x * x ∈ I ^ (k + 1) * I ^ (k + 1) := Ideal.mul_mem_mul hsxmem hxmem
    rw [← pow_add] at this
    exact Ideal.pow_le_pow_right (by omega) this
  have ha'mem : a' ∈ I ^ (k + 2) := by
    rw [ha'eq, hdiff]; exact (I ^ (k + 2)).mul_mem_left _ ((I ^ (k + 2)).neg_mem hsxx)
  have ha'fix : s a' = a' := by
    rw [ha', map_sub, map_mul, map_add, map_one, hsvinv, A.fix]
  have hw'unit : IsUnit (A.w * (1 + x)) := A.unit.mul (isUnit_one_add hxI)
  refine ⟨⟨A.w * (1 + x), hw'unit, a', ha'mem, ha'fix, ?_⟩, ?_⟩
  · have h1 : 1 + A.a = v * (1 + a') := by
      rw [ha']
      linear_combination (-(1 + A.a)) * Units.mul_inv vu + (1 + A.a) * ((vu⁻¹ : Bˣ) : B) * hvu'
    have hu' := A.eq
    rw [map_mul, map_add, map_one]
    linear_combination hu' + s A.w * A.w * h1 + s A.w * A.w * (1 + a') * hv
  · have : A.w * (1 + x) - A.w = A.w * x := by ring
    rw [this]; exact (I ^ (k + 1)).mul_mem_left _ hxmem

/-- The first approximation, from the hypothesis modulo `I`. -/
private theorem exists_base (hs : ∀ x, s (s x) = x) (h0 : IsUnitNormSurjectiveModulo s I)
    (u : Bˣ) (hu : s u = u) : Nonempty (Approx s I (u : B) 1) := by
  obtain ⟨w, hw⟩ := h0 u hu
  set n : Bˣ := Units.map (s : B →* B) w * w with hn
  have hnval : (n : B) = s w * w := rfl
  have hsn : s (n : B) = n := by rw [hnval, map_mul, hs, mul_comm]
  have hsninv : s ((n⁻¹ : Bˣ) : B) = ((n⁻¹ : Bˣ) : B) := by
    have h1 : s (n : B) * s ((n⁻¹ : Bˣ) : B) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    rw [hsn] at h1
    calc s ((n⁻¹ : Bˣ) : B) = ((n⁻¹ : Bˣ) : B) * ((n : B) * s ((n⁻¹ : Bˣ) : B)) := by
          rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = ((n⁻¹ : Bˣ) : B) := by rw [h1, mul_one]
  refine ⟨⟨w, w.isUnit, ((n⁻¹ : Bˣ) : B) * u - 1, ?_, ?_, ?_⟩⟩
  · rw [pow_one]
    have : ((n⁻¹ : Bˣ) : B) * u - 1 = ((n⁻¹ : Bˣ) : B) * ((u : B) - s w * w) := by
      rw [mul_sub, ← hnval, Units.inv_mul]
    rw [this]; exact I.mul_mem_left _ hw
  · rw [map_sub, map_mul, map_one, hsninv, hu]
  · rw [← hnval]
    calc (u : B) = (n : B) * ((n⁻¹ : Bˣ) : B) * u := by rw [Units.mul_inv, one_mul]
      _ = (n : B) * (1 + (((n⁻¹ : Bˣ) : B) * u - 1)) := by ring

private theorem smul_top_pow (n : ℕ) : (I ^ n • ⊤ : Submodule B B) = I ^ n := by
  rw [Ideal.smul_eq_mul, Ideal.mul_top]

/-- **Lifting unit norms along a complete ideal.** Let `s` be an involutive ring automorphism
of `B`, `I` an `s`-stable ideal with `B` `I`-adically complete, and `t ∈ B` with
`t + s(t) = 1`. If every `s`-fixed unit is a norm `s(w) w` of a unit modulo `I`, then every
`s`-fixed unit is a norm `s(w) w` of a unit. -/
theorem isUnitNormSurjective_of_isAdicComplete [IsAdicComplete I B]
    (hs : ∀ x, s (s x) = x) (hI : ∀ x ∈ I, s x ∈ I) (ht : ∃ t, t + s t = 1)
    (h0 : IsUnitNormSurjectiveModulo s I) : IsUnitNormSurjective s := by
  classical
  intro u hu
  obtain ⟨t, ht⟩ := ht
  have step : ∀ (k : ℕ) (A : Approx s I (u : B) (k + 1)),
      ∃ A' : Approx s I (u : B) (k + 2), A'.w - A.w ∈ I ^ (k + 1) :=
    fun k A => exists_step hs hI ht A
  let base : Approx s I (u : B) 1 := Classical.choice (exists_base hs h0 u hu)
  let seq : (k : ℕ) → Approx s I (u : B) (k + 1) := fun k =>
    Nat.rec (motive := fun k => Approx s I (u : B) (k + 1)) base
      (fun k A => Classical.choose (step k A)) k
  have hseq : ∀ k, (seq (k + 1)).w - (seq k).w ∈ I ^ (k + 1) := fun k =>
    Classical.choose_spec (step k (seq k))
  have hcauchy : ∀ {m n : ℕ}, m ≤ n → (seq n).w - (seq m).w ∈ I ^ (m + 1) := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n hmn ih =>
      have h1 := hseq n
      have h2 : (seq (n + 1)).w - (seq m).w =
          ((seq (n + 1)).w - (seq n).w) + ((seq n).w - (seq m).w) := by ring
      rw [h2]
      exact (I ^ (m + 1)).add_mem (Ideal.pow_le_pow_right (by omega) h1) ih
  obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := I) (fun k => (seq k).w) (fun {m n} hmn => by
    rw [SModEq.sub_mem, smul_top_pow]
    have := hcauchy hmn
    rw [← neg_sub]
    exact (I ^ m).neg_mem (Ideal.pow_le_pow_right (by omega) this))
  have hLmem : ∀ n, (seq n).w - L ∈ I ^ n := fun n => by
    have := hL n
    rwa [SModEq.sub_mem, smul_top_pow] at this
  have hLunit : IsUnit L := by
    have h := hLmem 1
    rw [pow_one] at h
    have : L = (seq 1).w + -((seq 1).w - L) := by ring
    rw [this]
    exact isUnit_add (seq 1).unit (I.neg_mem h)
  refine ⟨hLunit.unit, ?_⟩
  rw [IsUnit.unit_spec]
  have hzero : s L * L - u = 0 := by
    apply IsHausdorff.haus' (I := I)
    intro n
    rw [SModEq.sub_mem, sub_zero, smul_top_pow]
    set f := (seq n).w
    set e := L - f with he
    have heI : e ∈ I ^ n := by rw [he, ← neg_sub]; exact (I ^ n).neg_mem (hLmem n)
    have hseI : s e ∈ I ^ n := map_mem_pow_of_map_mem s I hI n e heI
    have haI : (seq n).a ∈ I ^ n := Ideal.pow_le_pow_right (by omega) (seq n).mem
    have hL' : L = f + e := by rw [he]; ring
    have hu' : (u : B) = s f * f * (1 + (seq n).a) := (seq n).eq
    have key : s L * L - u = s f * e + s e * f + s e * e - s f * f * (seq n).a := by
      rw [hL', map_add]; linear_combination -hu'
    rw [key]
    refine (I ^ n).sub_mem ((I ^ n).add_mem ((I ^ n).add_mem ?_ ?_) ?_) ?_
    · exact (I ^ n).mul_mem_left _ heI
    · exact (I ^ n).mul_mem_right _ hseI
    · exact (I ^ n).mul_mem_right _ hseI
    · exact (I ^ n).mul_mem_left _ haI
  linear_combination -hzero

end Lifting

end Langlands.Algebra
