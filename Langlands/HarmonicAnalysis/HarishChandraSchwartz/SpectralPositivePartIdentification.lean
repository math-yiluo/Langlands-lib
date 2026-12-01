import Langlands.Analysis.ShiftRecurrenceBound
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.WeakPartRecurrence
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # The positive part of a sequence that is eventually an orbit coefficient

Let `s` be a function on `ℤ` that is finite under translation, and suppose that
`s(k) = ℓ(Tᵏ y)` for all large `k`, for an endomorphism `T` of a finite-dimensional complex
space. Split the roots of the characteristic polynomial of `T` into those of modulus one and the
others, and split `y = y_w + y_s` accordingly. This module proves that the positive part of `s`
(the sum of its generalized eigencomponents with non-unitary exponents) is `k ↦ ℓ(Tᵏ y_s)` for
every `k` at least the dimension (`exists_positivePart_eq_of_tail`).
-/

noncomputable section

open Polynomial

namespace Langlands.HarishChandraSchwartz

open Langlands.Analysis (seqShift seqShift_apply seqShift_pow_apply aeval_seqShift_apply)

section Shift

/-- A linear map intertwining two endomorphisms intertwines every polynomial in them. -/
theorem comp_aeval_of_comp_eq {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] (Φ : V →ₗ[ℂ] W) (S : Module.End ℂ V) (T : Module.End ℂ W)
    (h : Φ ∘ₗ S = T ∘ₗ Φ) (p : ℂ[X]) : Φ ∘ₗ aeval S p = aeval T p ∘ₗ Φ := by
  have hpow : ∀ n : ℕ, Φ ∘ₗ (S ^ n) = (T ^ n) ∘ₗ Φ := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ, pow_succ, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
        ← LinearMap.comp_assoc, ih, LinearMap.comp_assoc, h, LinearMap.comp_assoc]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, hp, hq]
  | monomial n a =>
    refine LinearMap.ext fun v => ?_
    have hv := LinearMap.congr_fun (hpow n) v
    simp only [LinearMap.comp_apply] at hv
    simp only [LinearMap.comp_apply, aeval_monomial, Module.End.mul_apply,
      Module.algebraMap_end_apply, map_smul, hv]

/-- A function on `ℤ`, read on the integers `k₀ + k`, `k ∈ ℕ`. -/
def tailSeq (k₀ : ℕ) : (Multiplicative ℤ → ℂ) →ₗ[ℂ] (ℕ → ℂ) where
  toFun f k := f (Multiplicative.ofAdd ((k₀ + k : ℕ) : ℤ))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem tailSeq_apply (k₀ : ℕ) (f : Multiplicative ℤ → ℂ) (k : ℕ) :
    tailSeq k₀ f k = f (Multiplicative.ofAdd ((k₀ + k : ℕ) : ℤ)) := rfl

/-- Reading on a right half-line turns translation by `1` into the shift. -/
theorem tailSeq_comp (k₀ : ℕ) :
    tailSeq k₀ ∘ₗ HarmonicAnalysis.GroupAction.rightFunctions (Multiplicative.ofAdd (1 : ℤ)) =
      seqShift ∘ₗ tailSeq k₀ := by
  refine LinearMap.ext fun f => funext fun k => ?_
  simp only [LinearMap.comp_apply, tailSeq_apply, seqShift_apply,
    HarmonicAnalysis.GroupAction.rightFunctions_apply]
  congr 1

/-- The orbit coefficients `x ↦ (k ↦ ℓ(T^{k₀ + k} x))`. -/
def orbitSeq {W : Type*} [AddCommGroup W] [Module ℂ W] (T : Module.End ℂ W) (ℓ : W →ₗ[ℂ] ℂ)
    (k₀ : ℕ) : W →ₗ[ℂ] (ℕ → ℂ) where
  toFun x k := ℓ ((T ^ (k₀ + k)) x)
  map_add' x y := funext fun k => by simp
  map_smul' c x := funext fun k => by simp

theorem orbitSeq_apply {W : Type*} [AddCommGroup W] [Module ℂ W] (T : Module.End ℂ W)
    (ℓ : W →ₗ[ℂ] ℂ) (k₀ : ℕ) (x : W) (k : ℕ) :
    orbitSeq T ℓ k₀ x k = ℓ ((T ^ (k₀ + k)) x) := rfl

theorem orbitSeq_comp {W : Type*} [AddCommGroup W] [Module ℂ W] (T : Module.End ℂ W)
    (ℓ : W →ₗ[ℂ] ℂ) (k₀ : ℕ) : orbitSeq T ℓ k₀ ∘ₗ T = seqShift ∘ₗ orbitSeq T ℓ k₀ := by
  refine LinearMap.ext fun x => funext fun k => ?_
  simp only [LinearMap.comp_apply, orbitSeq_apply, seqShift_apply]
  rw [← Module.End.mul_apply, ← pow_succ]
  rfl

/-- **Backward uniqueness for a recurrence with nonzero constant term.** A sequence killed by a
polynomial `q` in the shift with `q(0) ≠ 0` and vanishing on a right half-line is zero. -/
theorem eq_zero_of_aeval_seqShift_of_tail (q : ℂ[X]) (hq : q.coeff 0 ≠ 0) {d : ℕ → ℂ}
    (h : aeval seqShift q d = 0) (k₀ : ℕ) (ht : ∀ k, k₀ ≤ k → d k = 0) : d = 0 := by
  have key : ∀ j k, k₀ ≤ k + j → d k = 0 := by
    intro j
    induction j with
    | zero => intro k hk; exact ht k (by simpa using hk)
    | succ j ih =>
      intro k hk
      have hrec := congrFun h k
      rw [aeval_seqShift_apply, Finset.sum_range_succ', Pi.zero_apply] at hrec
      have hrest : ∑ i ∈ Finset.range q.natDegree, q.coeff (i + 1) * d (k + (i + 1)) = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [ih (k + (i + 1)) (by omega), mul_zero]
      rw [hrest, zero_add, add_zero] at hrec
      exact (mul_eq_zero.1 hrec).resolve_left hq
  funext k
  exact key k₀ k (by omega)

end Shift

section Coprime

/-- Products of linear factors over disjoint root multisets are coprime. -/
theorem isCoprime_prod_X_sub_C {s t : Multiset ℂ} (h : ∀ z ∈ s, ∀ w ∈ t, z ≠ w) :
    IsCoprime (s.map fun z => X - C z).prod (t.map fun z => X - C z).prod := by
  induction s using Multiset.induction_on with
  | empty => simp [isCoprime_one_left]
  | cons z s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    refine IsCoprime.mul_left ?_ (ih fun z' hz' w hw => h z' (Multiset.mem_cons_of_mem hz') w hw)
    have hz : ∀ w ∈ t, z ≠ w := fun w hw => h z (Multiset.mem_cons_self z s) w hw
    clear ih h
    induction t using Multiset.induction_on with
    | empty => simp [isCoprime_one_right]
    | cons w t ih' =>
      rw [Multiset.map_cons, Multiset.prod_cons]
      refine IsCoprime.mul_right ?_ (ih' fun w' hw' => hz w' (Multiset.mem_cons_of_mem hw'))
      exact isCoprime_X_sub_C_of_isUnit_sub
        (sub_ne_zero.2 (hz w (Multiset.mem_cons_self w t))).isUnit

end Coprime

section Identification

variable {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

/-- **The positive part of an eventual orbit coefficient.** Let `s` be a right-finite function
on `ℤ` with `s(k) = ℓ(Tᵏ y)` for all `k ≥ k₀`. Write `p_w` and `p_s` for the products of
`X - z` over the roots `z` of the characteristic polynomial of `T` with `|z| = 1`, respectively
`|z| ≠ 1`. Then `y = y_w + y_s` with `p_w(T) y_w = 0`, `p_s(T) y_s = 0`, and the positive part of
`s` (along the translations of `ℤ`) is `ℓ(Tᵏ y_s)` at every `k ≥ dim W`. -/
theorem exists_positivePart_eq_of_tail (T : Module.End ℂ W) (ℓ : W →ₗ[ℂ] ℂ) (y : W)
    {s : Multiplicative ℤ → ℂ} (hs : IsRightFinite (MonoidHom.id (Multiplicative ℤ)).range s)
    (k₀ : ℕ) (htail : ∀ k : ℕ, k₀ ≤ k → s (Multiplicative.ofAdd (k : ℤ)) = ℓ ((T ^ k) y)) :
    ∃ yw ys : W, y = yw + ys ∧
      aeval T ((T.charpoly.roots.filter fun z => ‖z‖ = 1).map fun z => X - C z).prod yw = 0 ∧
      aeval T ((T.charpoly.roots.filter fun z => ‖z‖ ≠ 1).map fun z => X - C z).prod ys = 0 ∧
      ∀ k : ℕ, Module.finrank ℂ W ≤ k →
        positivePart (MonoidHom.id (Multiplicative ℤ)) s (Multiplicative.ofAdd (k : ℤ)) =
          ℓ ((T ^ k) ys) := by
  classical
  set p := T.charpoly with hpdef
  set sw := p.roots.filter fun z => ‖z‖ = 1 with hsw
  set sp := p.roots.filter fun z => ‖z‖ ≠ 1 with hsp
  set pw := (sw.map fun z => X - C z).prod with hpw
  set pp := (sp.map fun z => X - C z).prod with hpp
  have hp : pw * pp = p := by
    rw [hpw, hpp, ← Multiset.prod_add, ← Multiset.map_add, hsw, hsp, Multiset.filter_add_not]
    exact prod_multiset_X_sub_C_of_monic_of_roots_card_eq (LinearMap.charpoly_monic T)
      IsAlgClosed.card_roots_eq_natDegree
  have hpy : ∀ x : W, aeval T p x = 0 := fun x => by
    rw [hpdef, LinearMap.aeval_self_charpoly, LinearMap.zero_apply]
  have hcop : IsCoprime pw pp := isCoprime_prod_X_sub_C fun z hz w hw hzw => by
    rw [hsw, Multiset.mem_filter] at hz
    rw [hsp, Multiset.mem_filter] at hw
    exact hw.2 (hzw ▸ hz.2)
  obtain ⟨a, b, hab⟩ := hcop
  set yw := aeval T (b * pp) y with hyw
  set ys := aeval T (a * pw) y with hys
  have hy : y = yw + ys := by
    rw [hyw, hys, ← LinearMap.add_apply, ← map_add, add_comm, hab, map_one, Module.End.one_apply]
  have hyw0 : aeval T pw yw = 0 := by
    rw [hyw, ← Module.End.mul_apply, ← map_mul, show pw * (b * pp) = b * p by rw [← hp]; ring,
      map_mul, Module.End.mul_apply, hpy, map_zero]
  have hys0 : aeval T pp ys = 0 := by
    rw [hys, ← Module.End.mul_apply, ← map_mul, show pp * (a * pw) = a * p by rw [← hp]; ring,
      map_mul, Module.End.mul_apply, hpy, map_zero]
  refine ⟨yw, ys, hy, hyw0, hys0, ?_⟩
  set S := HarmonicAnalysis.GroupAction.rightFunctions (Multiplicative.ofAdd (1 : ℤ)) with hS
  have hint : ∀ (k₁ : ℕ) (q : ℂ[X]) (f : Multiplicative ℤ → ℂ),
      tailSeq k₁ (aeval S q f) = aeval seqShift q (tailSeq k₁ f) := fun k₁ q f =>
    LinearMap.congr_fun (comp_aeval_of_comp_eq (tailSeq k₁) S seqShift (tailSeq_comp k₁) q) f
  have hinto : ∀ (k₁ : ℕ) (q : ℂ[X]) (x : W),
      orbitSeq T ℓ k₁ (aeval T q x) = aeval seqShift q (orbitSeq T ℓ k₁ x) := fun k₁ q x =>
    LinearMap.congr_fun (comp_aeval_of_comp_eq (orbitSeq T ℓ k₁) T seqShift
      (orbitSeq_comp T ℓ k₁) q) x
  have htail' : tailSeq k₀ s = orbitSeq T ℓ k₀ y :=
    funext fun k => htail (k₀ + k) (Nat.le_add_right _ _)
  -- the characteristic polynomial of `T` kills `s`
  have hps : aeval S (pw * pp) s = 0 := by
    rw [hp]
    refine eq_zero_of_isRightFinite_of_tail
      (isRightFinite_aeval (MonoidHom.mem_range.mpr ⟨_, rfl⟩) p hs) k₀ fun n hn => ?_
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = ((k₀ + k : ℕ) : ℤ) := ⟨(n - k₀).toNat, by omega⟩
    have h1 := congrFun (hint k₀ p s) k
    rw [htail', ← hinto, hpy, map_zero] at h1
    exact h1
  obtain ⟨hW, hP⟩ := aeval_weakPart_positivePart_eq_zero (MonoidHom.id (Multiplicative ℤ)) sw sp
    (fun z hz => (Multiset.mem_filter.1 hz).2) (fun z hz => (Multiset.mem_filter.1 hz).2)
    (mem_sup_of_isRightFinite _ hs) hps
  set P := positivePart (MonoidHom.id (Multiplicative ℤ)) s with hPdef
  set Wk := weakPart (MonoidHom.id (Multiplicative ℤ)) s with hWkdef
  have hP' : aeval S pp P = 0 := hP
  have hW' : aeval S pw Wk = 0 := hW
  have hpe : ∀ k₁ : ℕ, aeval seqShift pp (tailSeq k₁ P - orbitSeq T ℓ k₁ ys) = 0 := by
    intro k₁
    rw [map_sub, ← hint, ← hinto, hP', hys0, map_zero, map_zero, sub_zero]
  -- on the tail beyond `k₀`, the positive part is the orbit coefficient of `y_s`
  have hzero : tailSeq k₀ P - orbitSeq T ℓ k₀ ys = 0 := by
    set e := tailSeq k₀ P - orbitSeq T ℓ k₀ ys with he_def
    have he : e = orbitSeq T ℓ k₀ yw - tailSeq k₀ Wk := by
      have h1 : tailSeq k₀ Wk + tailSeq k₀ P = orbitSeq T ℓ k₀ yw + orbitSeq T ℓ k₀ ys := by
        rw [← map_add, ← map_add, hWkdef, hPdef, weakPart_add_positivePart, ← hy, htail']
      rw [he_def, sub_eq_sub_iff_add_eq_add, add_comm]
      exact h1
    have hwe : aeval seqShift pw e = 0 := by
      rw [he, map_sub, ← hint, ← hinto, hW', hyw0, map_zero, map_zero, sub_zero]
    calc e = aeval seqShift (a * pw + b * pp) e := by
          rw [hab, map_one, Module.End.one_apply]
      _ = aeval seqShift a (aeval seqShift pw e) + aeval seqShift b (aeval seqShift pp e) := by
          rw [map_add, map_mul, map_mul]
          rfl
      _ = 0 := by rw [hwe, hpe, map_zero, map_zero, add_zero]
  -- split off the zero roots of `p_s`
  set sp0 := sp.filter fun z => z = 0 with hsp0
  set sp' := sp.filter fun z => ¬ z = 0 with hsp'
  set m := Multiset.card sp0 with hm
  set pp' := (sp'.map fun z => X - C z).prod with hpp'
  have hppm : pp = X ^ m * pp' := by
    rw [hpp, hpp', ← Multiset.filter_add_not (fun z => z = 0) sp, Multiset.map_add,
      Multiset.prod_add]
    congr 1
    rw [← hsp0, Multiset.map_congr rfl (g := fun _ => X) (fun z hz => by
      rw [(Multiset.mem_filter.1 hz).2, map_zero, sub_zero]), Multiset.map_const',
      Multiset.prod_replicate]
  have hpp'0 : pp'.coeff 0 ≠ 0 := by
    rw [coeff_zero_eq_eval_zero, hpp', eval_multiset_prod, Multiset.map_map]
    refine Multiset.prod_ne_zero fun h0 => ?_
    obtain ⟨z, hz, hz0⟩ := Multiset.mem_map.1 h0
    simp only [Function.comp_apply, eval_sub, eval_X, eval_C, zero_sub, neg_eq_zero] at hz0
    exact (Multiset.mem_filter.1 hz).2 hz0
  have hmD : m ≤ Module.finrank ℂ W := by
    calc m ≤ Multiset.card sp := Multiset.card_le_card (Multiset.filter_le _ _)
      _ ≤ Multiset.card p.roots := Multiset.card_le_card (Multiset.filter_le _ _)
      _ ≤ p.natDegree := card_roots' p
      _ = Module.finrank ℂ W := LinearMap.charpoly_natDegree T
  -- backward extension from the tail down to `m`
  have hshift : (seqShift ^ m) (tailSeq 0 P - orbitSeq T ℓ 0 ys) =
      tailSeq m P - orbitSeq T ℓ m ys := by
    funext k
    rw [seqShift_pow_apply]
    simp only [Pi.sub_apply, tailSeq_apply, orbitSeq_apply]
    rw [show 0 + (k + m) = m + k by omega]
  have hrec' : aeval seqShift pp' (tailSeq m P - orbitSeq T ℓ m ys) = 0 := by
    rw [← hshift, ← Module.End.mul_apply, show aeval seqShift pp' * seqShift ^ m =
      aeval seqShift pp by rw [hppm, mul_comm, map_mul, map_pow, aeval_X]]
    exact hpe 0
  have hfin : tailSeq m P - orbitSeq T ℓ m ys = 0 := by
    refine eq_zero_of_aeval_seqShift_of_tail pp' hpp'0 hrec' k₀ fun k hk => ?_
    have h1 := congrFun hzero (m + k - k₀)
    simp only [Pi.sub_apply, Pi.zero_apply, tailSeq_apply, orbitSeq_apply] at h1 ⊢
    rw [show k₀ + (m + k - k₀) = m + k by omega] at h1
    exact h1
  intro k hk
  have h1 := congrFun hfin (k - m)
  simp only [Pi.sub_apply, Pi.zero_apply, tailSeq_apply, orbitSeq_apply,
    show m + (k - m) = k by omega] at h1
  exact sub_eq_zero.1 h1

end Identification

end Langlands.HarishChandraSchwartz
