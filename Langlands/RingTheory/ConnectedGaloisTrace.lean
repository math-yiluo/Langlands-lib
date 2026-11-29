import Mathlib.RingTheory.Unramified.Finite
import Mathlib.RingTheory.Invariant.Basic
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.FieldTheory.Finite.Basic

/-!
# Trace-one elements and Frobenius-fixed elements of connected rings

Two facts about a commutative ring `B` without nontrivial idempotents. If `B` is a formally
unramified `R`-algebra of essentially finite type and a finite group `G` acts faithfully on `B`
by `R`-algebra automorphisms, some `t : B` has `∑ g, g • t = 1`. If `B` has prime
characteristic `p`, the solutions of `b ^ p = b` are the elements of the prime field.
-/

namespace Langlands.ConnectedRing

open scoped TensorProduct
open Polynomial

section Trace

variable {R B G : Type*} [CommRing R] [CommRing B] [Algebra R B] [Group G]
  [MulSemiringAction G B] [SMulCommClass G R B]

variable (R) in
/-- The multiplication `x ⊗ y ↦ x * g • y` of `B ⊗[R] B`, twisted by `g`. -/
noncomputable def twistedMul (g : G) : B ⊗[R] B →ₐ[R] B :=
  Algebra.TensorProduct.lift (AlgHom.id R B) (MulSemiringAction.toAlgHom R B g)
    fun _ _ => Commute.all _ _

theorem twistedMul_tmul (g : G) (x y : B) : twistedMul R g (x ⊗ₜ[R] y) = x * g • y := by
  simp [twistedMul]

theorem twistedMul_one_apply (u : B ⊗[R] B) :
    twistedMul R (1 : G) u = Algebra.TensorProduct.lmul' R u := by
  induction u using TensorProduct.inductionOn with
  | tmul x y => rw [twistedMul_tmul, one_smul, Algebra.TensorProduct.lmul'_apply_tmul]
  | add u v hu hv => rw [map_add, map_add, hu, hv]

/-- **Trace-one elements.** Let `B` be a formally unramified `R`-algebra of essentially finite
type without nontrivial idempotents, with a faithful action of a finite group `G` by
`R`-algebra automorphisms. Then some `t : B` has trace `∑ g, g • t = 1`. -/
theorem exists_sum_smul_eq_one [Fintype G] [Algebra.EssFiniteType R B]
    [Algebra.FormallyUnramified R B]
    (hfaith : ∀ g : G, (∀ b : B, g • b = b) → g = 1)
    (hconn : ∀ e : B, IsIdempotentElem e → e = 0 ∨ e = 1) :
    ∃ t : B, ∑ g : G, g • t = 1 := by
  classical
  obtain ⟨e, he, he1⟩ :=
    (Algebra.FormallyUnramified.iff_exists_tensorProduct (R := R) (S := B)).1 inferInstance
  have hmul : ∀ u : B ⊗[R] B, e * u = e * (Algebra.TensorProduct.lmul' R u ⊗ₜ[R] 1) := by
    intro u
    induction u using TensorProduct.inductionOn with
    | tmul x y =>
      have h1 : e * ((1 : B) ⊗ₜ[R] y) = e * (y ⊗ₜ[R] (1 : B)) := by
        have h := he y
        rw [sub_mul, sub_eq_zero] at h
        rw [mul_comm e, h, mul_comm]
      calc e * (x ⊗ₜ[R] y) = e * ((1 : B) ⊗ₜ[R] y) * (x ⊗ₜ[R] (1 : B)) := by
            rw [mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
        _ = e * (y ⊗ₜ[R] (1 : B)) * (x ⊗ₜ[R] (1 : B)) := by rw [h1]
        _ = e * ((x * y) ⊗ₜ[R] (1 : B)) := by
            rw [mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_comm y x]
        _ = _ := by rw [Algebra.TensorProduct.lmul'_apply_tmul]
    | add u v hu hv => rw [mul_add, hu, hv, map_add, TensorProduct.add_tmul, mul_add]
  have hidem : IsIdempotentElem e := by
    change e * e = e
    rw [hmul e, he1, ← Algebra.TensorProduct.one_def, mul_one]
  have hs_idem : ∀ g : G, IsIdempotentElem (twistedMul R g e) := fun g =>
    hidem.map (twistedMul R g)
  have hs_one : twistedMul R (1 : G) e = 1 := by rw [twistedMul_one_apply, he1]
  have hs_ann : ∀ (g : G) (b : B), (g • b - b) * twistedMul R g e = 0 := by
    intro g b
    have h := congrArg (twistedMul R g) (he b)
    rw [map_mul, map_sub, twistedMul_tmul, twistedMul_tmul, map_zero, one_mul, smul_one,
      mul_one] at h
    exact h
  have hs_ne : ∀ g : G, g ≠ 1 → twistedMul R g e = 0 := by
    intro g hg
    rcases hconn _ (hs_idem g) with h | h
    · exact h
    · refine absurd (hfaith g fun b => ?_) hg
      have h' := hs_ann g b
      rw [h, mul_one, sub_eq_zero] at h'
      exact h'
  have hsum : ∑ g : G, twistedMul R g e = 1 := by
    rw [Finset.sum_eq_single 1 (fun g _ hg => hs_ne g hg) (by simp), hs_one]
  obtain ⟨S, hS⟩ := TensorProduct.exists_finset e
  let T : B → B := fun y => ∑ g : G, g • y
  have hT_fixed : ∀ (y : B) (h : G), h • T y = T y := by
    intro y h
    simp only [T, Finset.smul_sum, smul_smul]
    exact Fintype.sum_bijective (h * ·) (Group.mulLeft_bijective h) _ _ fun _ => rfl
  have hsum' : ∑ xy ∈ S, xy.1 * T xy.2 = 1 := by
    rw [← hsum, hS]
    simp only [map_sum, twistedMul_tmul, T, Finset.mul_sum]
    exact Finset.sum_comm
  let A := FixedPoints.subalgebra R B G
  let I : Ideal A :=
    { carrier := {c | ∃ y, T y = (c : B)}
      add_mem' := by
        rintro a b ⟨y, hy⟩ ⟨y', hy'⟩
        refine ⟨y + y', ?_⟩
        simp only [T, smul_add, Finset.sum_add_distrib] at hy hy' ⊢
        rw [hy, hy']
        rfl
      zero_mem' := ⟨0, by simp [T]⟩
      smul_mem' := by
        rintro c a ⟨y, hy⟩
        refine ⟨(c : B) * y, ?_⟩
        have hc : ∀ g : G, g • (c : B) = c := fun g => c.2 g
        simp only [T, smul_mul', hc, ← Finset.mul_sum] at hy ⊢
        rw [hy]
        rfl }
  have hI : I.map (algebraMap A B) = ⊤ := by
    rw [Ideal.eq_top_iff_one, ← hsum']
    refine Ideal.sum_mem _ fun xy _ => Ideal.mul_mem_left _ _ ?_
    have hmem : (⟨T xy.2, hT_fixed xy.2⟩ : A) ∈ I := ⟨xy.2, rfl⟩
    exact Ideal.mem_map_of_mem _ hmem
  have hint : (algebraMap A B).IsIntegral := (Algebra.IsInvariant.isIntegral A B G).1
  rw [Ideal.map_eq_top_iff _ Subtype.val_injective hint] at hI
  obtain ⟨t, ht⟩ : (1 : A) ∈ I := hI ▸ Submodule.mem_top
  exact ⟨t, ht⟩

end Trace

section Frobenius

variable {B : Type*} [CommRing B] {p : ℕ} [Fact p.Prime] [CharP B p]

/-- `∏_{a ∈ 𝔽_p} (x - a) = x ^ p - x` in a ring of characteristic `p`. -/
theorem prod_sub_castHom (x : B) :
    ∏ a : ZMod p, (x - ZMod.castHom (dvd_refl p) B a) = x ^ p - x := by
  have hp := (Fact.out : p.Prime)
  have hroots : (X ^ p - X : (ZMod p)[X]).roots = Finset.univ.val := by
    have h := FiniteField.roots_X_pow_card_sub_X (ZMod p)
    rwa [ZMod.card] at h
  have hmonic : (X ^ p - X : (ZMod p)[X]).Monic :=
    monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hp.one_lt)
  have hcard : Multiset.card (X ^ p - X : (ZMod p)[X]).roots =
      (X ^ p - X : (ZMod p)[X]).natDegree := by
    rw [hroots, FiniteField.X_pow_card_sub_X_natDegree_eq _ hp.one_lt]
    simp
  have e := congrArg (eval₂ (ZMod.castHom (dvd_refl p) B) x)
    (prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmonic hcard)
  rw [hroots] at e
  simp only [eval₂_multiset_prod, Multiset.map_map, Function.comp_def, eval₂_sub, eval₂_X,
    eval₂_C, eval₂_X_pow] at e
  exact e

/-- **Frobenius-fixed elements.** In a ring of prime characteristic `p` without nontrivial
idempotents, every `b` with `b ^ p = b` lies in the image of `ZMod p`. -/
theorem exists_castHom_eq_of_pow_eq_self
    (hconn : ∀ e : B, IsIdempotentElem e → e = 0 ∨ e = 1) {b : B} (hb : b ^ p = b) :
    ∃ a : ZMod p, ZMod.castHom (dvd_refl p) B a = b := by
  have hp := (Fact.out : p.Prime)
  have : Nontrivial B := CharP.nontrivial_of_char_ne_one hp.one_lt.ne'
  obtain ⟨m, hm⟩ : ∃ m, p = m + 2 := ⟨p - 2, by have := hp.two_le; omega⟩
  let ι := ZMod.castHom (dvd_refl p) B
  have hfrob : ∀ a : ZMod p, (b - ι a) ^ p = b - ι a := by
    intro a
    rw [sub_pow_char, hb, ← map_pow, ZMod.pow_card]
  have hpow : ∀ x : B, x ^ p = x ^ (m + 2) := fun x => congrArg (x ^ ·) hm
  have hidem : ∀ a : ZMod p, IsIdempotentElem ((b - ι a) ^ (m + 1)) := by
    intro a
    change (b - ι a) ^ (m + 1) * (b - ι a) ^ (m + 1) = (b - ι a) ^ (m + 1)
    have h := (hpow _).symm.trans (hfrob a)
    calc (b - ι a) ^ (m + 1) * (b - ι a) ^ (m + 1) = (b - ι a) ^ m * (b - ι a) ^ (m + 2) := by
          ring
      _ = (b - ι a) ^ m * (b - ι a) := by rw [h]
      _ = (b - ι a) ^ (m + 1) := by ring
  by_contra hne
  push Not at hne
  have hone : ∀ a : ZMod p, (b - ι a) ^ (m + 1) = 1 := by
    intro a
    rcases hconn _ (hidem a) with h | h
    · refine absurd ?_ (hne a)
      have h' := (hpow _).symm.trans (hfrob a)
      rw [pow_succ, h, zero_mul] at h'
      exact (sub_eq_zero.1 h'.symm).symm
    · exact h
  have hprod := prod_sub_castHom (p := p) b
  rw [hb, sub_self] at hprod
  have h1 : ∏ a : ZMod p, (b - ι a) ^ (m + 1) = 1 := by
    rw [Finset.prod_congr rfl fun a _ => hone a, Finset.prod_const_one]
  rw [Finset.prod_pow, hprod, zero_pow (Nat.succ_ne_zero m)] at h1
  exact zero_ne_one h1

end Frobenius

end Langlands.ConnectedRing
