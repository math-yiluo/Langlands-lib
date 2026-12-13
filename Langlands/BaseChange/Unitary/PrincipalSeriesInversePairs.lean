import Langlands.Combinatorics.FiniteOccurrenceMatching
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.List.OfFn

/-! # Pairing the eigenvalues in a self-dual list of product one -/

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary.PrincipalSeries

open List

/-- The diagonal parameters can be put in inverse pairs across the antidiagonal. -/
def HasInversePairing {n : ℕ} (f : Fin n → ℂˣ) : Prop :=
  ∃ p : Equiv.Perm (Fin n), ∀ i, f (p i.rev) = (f (p i))⁻¹

private theorem unique_nontrivial_self_inverse (a b : ℂˣ) (ha : a⁻¹ = a) (hb : b⁻¹ = b)
    (ha' : a ≠ 1) (hb' : b ≠ 1) : a = b := by
  have h (x : ℂˣ) (hx : x⁻¹ = x) (hne : x ≠ 1) : (x : ℂ) = -1 := by
    have he : x ^ 2 = 1 := by rw [pow_two]; exact (congrArg (x * ·) hx.symm).trans (mul_inv_cancel x)
    have he' : (x : ℂ) ^ 2 = 1 := by rw [← Units.val_pow_eq_pow_val, he, Units.val_one]
    exact (sq_eq_one_iff.mp he').resolve_left (fun h => hne (Units.ext h))
  exact Units.ext ((h a ha ha').trans (h b hb hb').symm)

private theorem exists_inverse_pair (l : List ℂˣ) (hs : (l.map Inv.inv).Perm l)
    (hp : l.prod = 1) (hne : ∃ a ∈ l, a ≠ 1) : ∃ a t, l.Perm (a :: a⁻¹ :: t) := by
  classical
  by_cases h : ∃ a ∈ l, a⁻¹ ≠ a
  · obtain ⟨a, ha, he⟩ := h
    have hmem : a⁻¹ ∈ l := hs.mem_iff.mp (mem_map.mpr ⟨a, ha, rfl⟩)
    have ht : a⁻¹ ∈ l.erase a := (mem_erase_of_ne he).mpr hmem
    exact ⟨a, _, (perm_cons_erase ha).trans ((perm_cons_erase ht).cons a)⟩
  push Not at h
  obtain ⟨a, ha, ha'⟩ := hne
  have hpa := (perm_cons_erase ha).prod_eq.symm.trans hp
  have ht : ∃ b ∈ l.erase a, b ≠ 1 := by
    by_contra! h1
    have hrep := eq_replicate_of_mem h1
    rw [prod_cons, hrep, prod_replicate, one_pow, mul_one] at hpa
    exact ha' hpa
  obtain ⟨b, hb, hb'⟩ := ht
  have he := unique_nontrivial_self_inverse a b (h a ha) (h b (mem_of_mem_erase hb)) ha' hb'
  have he' : a⁻¹ = b := (h a ha).trans he
  rw [← he'] at hb
  exact ⟨a, _, (perm_cons_erase ha).trans ((perm_cons_erase hb).cons a)⟩

private theorem inverse_reverse (l : List ℂˣ) (hs : (l.map Inv.inv).Perm l)
    (hp : l.prod = 1) : ∃ u : List ℂˣ, u.Perm l ∧ u.reverse = u.map Inv.inv := by
  induction l using WellFounded.induction (measure (fun l : List ℂˣ => l.length)).wf with
  | h l ih =>
    by_cases hn : ∃ a ∈ l, a ≠ 1
    · obtain ⟨a, t, ht⟩ := exists_inverse_pair l hs hp hn
      have hs' := ((ht.map Inv.inv).symm.trans hs).trans ht
      simp only [map_cons, inv_inv] at hs'
      have hperm : (t.map Inv.inv).Perm t :=
        ((hs'.trans (Perm.swap _ _ _)).cons_inv).cons_inv
      have hp' := ht.prod_eq.symm.trans hp
      simp only [prod_cons, mul_inv_cancel_left] at hp'
      have hlt : t.length < l.length := by simp [ht.length_eq]; omega
      obtain ⟨u, hu, he⟩ := ih t hlt hperm hp'
      refine ⟨a :: (u ++ [a⁻¹]), ?_, ?_⟩
      · refine Perm.trans ?_ ht.symm
        apply Perm.cons
        exact (perm_append_comm.trans (hu.cons _))
      · simp [he]
    push Not at hn
    refine ⟨l, Perm.refl _, ?_⟩
    rw [eq_replicate_of_mem hn]
    simp

/-- An inversion-stable tuple whose product is one admits a symmetric ordering. -/
theorem hasInversePairing_of_perm {n : ℕ} (f : Fin n → ℂˣ)
    (p : Equiv.Perm (Fin n)) (hp : ∀ i, f (p i) = (f i)⁻¹) (hprod : ∏ i, f i = 1) :
    HasInversePairing f := by
  have hs : ((ofFn f).map Inv.inv).Perm (ofFn f) := by
    rw [map_ofFn, show Inv.inv ∘ f = f ∘ p from funext fun i => (hp i).symm]
    exact p.ofFn_comp_perm f
  obtain ⟨l, hl, he⟩ := inverse_reverse _ hs (by rwa [Fin.prod_ofFn])
  have hlen : l.length = n := hl.length_eq.trans length_ofFn
  let g : Fin n → ℂˣ := fun i => l.get (Fin.cast hlen.symm i)
  have hg : ofFn g = l := by
    apply List.ext_getElem (by simp [hlen])
    intro j hj hk
    simp only [List.getElem_ofFn, g, get_eq_getElem, Fin.val_cast]
  obtain ⟨q, hq⟩ := Langlands.Combinatorics.exists_equiv_of_ofFn_multiset_eq g f
    (Quotient.sound (hg.symm ▸ hl : (ofFn g).Perm (ofFn f)))
  refine ⟨q, fun i => ?_⟩
  rw [← hq, ← hq]
  have he' := congrArg (fun l : List ℂˣ => l[i.val]?) he
  rw [getElem?_eq_getElem (by simp [hlen]), getElem?_eq_getElem (by simp [hlen])] at he'
  simp only [getElem_reverse, getElem_map, Option.some.injEq] at he'
  simpa only [g, get_eq_getElem, Fin.val_cast, Fin.val_rev, hlen, Nat.sub_sub, Nat.add_comm 1] using he'

end Langlands.BaseChange.Unitary.PrincipalSeries
