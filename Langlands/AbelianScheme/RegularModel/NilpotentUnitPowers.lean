import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent

/-! # Powers of units congruent to one -/

universe u

open Polynomial

namespace Langlands.AbelianScheme.RegularModel

section Rings

variable {A B : Type u} [CommRing A] [CommRing B]

/-- A ring map that is surjective with nilpotent kernel reflects units. -/
lemma isUnit_of_map_isUnit_of_nilpotent_ker (f : A →+* B) (hf : Function.Surjective f)
    (hker : IsNilpotent (RingHom.ker f)) {a : A} (ha : IsUnit (f a)) : IsUnit a := by
  apply hker.isUnit_quotient_mk_iff.mp
  apply (isUnit_map_iff (f.quotientKerEquivOfSurjective hf) _).mp
  rwa [RingHom.quotientKerEquivOfSurjective_apply_mk]

/-- A simple root of a monic polynomial lifts uniquely across a nilpotent quotient. -/
lemma existsUnique_simpleRootLift (f : A →+* B) (hf : Function.Surjective f)
    (hker : IsNilpotent (RingHom.ker f)) (P : A[X]) (hP : P.Monic) (b : B)
    (hb : (P.map f).eval b = 0) (hder : IsUnit ((P.derivative.map f).eval b)) :
    ∃! a : A, f a = b ∧ P.eval a = 0 := by
  let : Algebra A B := f.toAlgebra
  let q : A →ₐ[A] B := Algebra.ofId A B
  let E : StandardEtalePair A := ⟨P, hP, P.derivative, 1, 0, 1, by simp⟩
  have hb' : E.HasMap b := by
    change aeval b P = 0 ∧ IsUnit (aeval b P.derivative)
    simpa only [← eval_map_algebraMap] using ⟨hb, hder⟩
  let t := Algebra.FormallySmooth.liftOfSurjective (E.lift b hb') q hf hker
  have ht : f (t E.X) = b := by
    change q (t E.X) = b
    exact (Algebra.FormallySmooth.liftOfSurjective_apply (E.lift b hb') q hf hker E.X).trans
      (E.lift_X _ _)
  refine ⟨t E.X, ⟨ht, ?_⟩, ?_⟩
  · have h := (E.hasMap_X.map t).1
    change aeval (t E.X) P = 0 at h
    exact h
  · intro a ha
    have hda : IsUnit (P.derivative.eval a) := by
      apply isUnit_of_map_isUnit_of_nilpotent_ker f hf hker
      rwa [← eval_map_apply, ha.1]
    have ha' : E.HasMap a := by
      change aeval a P = 0 ∧ IsUnit (aeval a P.derivative)
      exact ⟨ha.2, hda⟩
    have h : E.lift a ha' = t := by
      apply Algebra.FormallyUnramified.lift_unique' q hker
      refine Eq.trans ?_ (Algebra.FormallySmooth.comp_liftOfSurjective
        (E.lift b hb') q hf hker).symm
      apply StandardEtalePair.hom_ext
      rw [AlgHom.comp_apply, StandardEtalePair.lift_X, StandardEtalePair.lift_X]
      exact ha.1
    simpa only [StandardEtalePair.lift_X] using congrArg (fun t' : E.Ring →ₐ[A] A => t' E.X) h

/-- In a nilpotent unit kernel, taking an invertible positive power is bijective. -/
lemma existsUnique_unitPowLift (f : A →+* B) (hf : Function.Surjective f)
    (hker : IsNilpotent (RingHom.ker f)) {h : ℕ} (hh : h ≠ 0) (hu : IsUnit (h : A))
    (v : Aˣ) (hv : Units.map f.toMonoidHom v = 1) :
    ∃! w : Aˣ, Units.map f.toMonoidHom w = 1 ∧ w ^ h = v := by
  have hv' : f (v : A) = 1 := congrArg Units.val hv
  let P : A[X] := X ^ h - C (v : A)
  have hp : P.Monic := monic_X_pow_sub_C _ hh
  have he : (P.map f).eval (1 : B) = 0 := by simp [P, hv']
  have hd : IsUnit ((P.derivative.map f).eval (1 : B)) := by
    simpa [P, derivative_X_pow] using hu.map f
  obtain ⟨a, ha, huniq⟩ := existsUnique_simpleRootLift f hf hker P hp 1 he hd
  have hau : IsUnit a := isUnit_of_map_isUnit_of_nilpotent_ker f hf hker (ha.1 ▸ isUnit_one)
  refine ⟨hau.unit, ⟨?_, ?_⟩, ?_⟩
  · apply Units.ext
    change f (hau.unit : A) = 1
    rw [hau.unit_spec]
    exact ha.1
  · apply Units.ext
    simpa [P, sub_eq_zero] using ha.2
  · intro w hw
    apply Units.ext
    rw [hau.unit_spec]
    apply huniq
    refine ⟨congrArg Units.val hw.1, ?_⟩
    simpa [P, sub_eq_zero] using congrArg Units.val hw.2

/-- When `p` vanishes modulo a nilpotent kernel, a uniform power of `p` kills the unit kernel. -/
lemma unit_pow_primePow_eq_one (f : A →+* B) {p n : ℕ} (hp : (p : B) = 0)
    (hn : (RingHom.ker f) ^ (n + 1) = ⊥) (v : Aˣ)
    (hv : Units.map f.toMonoidHom v = 1) : v ^ (p ^ n) = 1 := by
  set J := RingHom.ker f
  have hpJ : (p : A) ∈ J := by simpa [J, RingHom.mem_ker] using hp
  have step (k : ℕ) {a : A} (ha : a - 1 ∈ J ^ (k + 1)) : a ^ p - 1 ∈ J ^ (k + 2) := by
    obtain ⟨c, hc⟩ := exists_mul_sq_add_linear_part_eq_eval_add (X ^ p : A[X]) 1 (a - 1)
    have hd : c * (a - 1) ^ 2 + (p : A) * (a - 1) + 1 = a ^ p := by
      simpa [derivative_X_pow, show 1 + (a - 1) = a by ring] using hc
    rw [← hd, add_sub_cancel_right]
    apply Ideal.add_mem
    · apply Ideal.mul_mem_left
      apply Ideal.pow_le_pow_right (I := J) (show k + 2 ≤ (k + 1) * 2 by omega)
      rw [pow_mul]
      exact Ideal.pow_mem_pow ha _
    · rw [show k + 2 = 1 + (k + 1) by omega, pow_add, pow_one]
      exact Ideal.mul_mem_mul hpJ ha
  have hm (k : ℕ) : (v : A) ^ (p ^ k) - 1 ∈ J ^ (k + 1) := by
    induction k with
    | zero =>
        simp only [pow_zero, pow_one, Nat.zero_add]
        change v.val - 1 ∈ RingHom.ker f
        rw [RingHom.mem_ker, map_sub, map_one, show f (v : A) = 1 from congrArg Units.val hv,
          sub_self]
    | succ k ih => simpa only [pow_succ p, pow_mul] using step k ih
  apply Units.ext
  have := hm n
  rw [hn, Ideal.mem_bot, sub_eq_zero] at this
  exact this

end Rings

end Langlands.AbelianScheme.RegularModel
