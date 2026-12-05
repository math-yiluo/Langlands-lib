import Langlands.Shimura.Unitary.KottwitzSatakeInputStatements
import Mathlib.Data.Fin.Tuple.Sort

/-! # Dominant representatives for the fixed cocharacter lattice -/

noncomputable section

set_option autoImplicit false

universe u

namespace Langlands.Shimura.KottwitzLocal

open KottwitzDual

variable {E : Type u} [Field E] {n : ℕ}

/-- Dominance for the upper triangular Borel in the CM-section coordinates. -/
def IsDominantCocharacter (a : Cocharacter E n) : Prop :=
  ∀ τ, Antitone (a.2 τ)

/-- The permutation of indices induced by a CM permutation at the label `τ`. -/
def cocharIndexPerm (G : CMPerm (E →+* ℝ)) (τ : E →+* ℝ) : Equiv.Perm (Fin n) :=
  if CMPerm.crosses G τ then Fin.revPerm else 1

theorem isGaloisFixedWeylElement_iff (G : CMPerm (E →+* ℝ))
    (w : (E →+* ℝ) → Equiv.Perm (Fin n)) :
    IsGaloisFixedWeylElement G w ↔
      ∀ τ k, (w (CMPerm.base G τ)).symm (cocharIndexPerm G τ k) =
        cocharIndexPerm G τ ((w τ).symm k) := by
  constructor
  · intro h τ k
    let a : Cocharacter E n := (0, fun _ j => (j : ℤ))
    have he := congrArg (fun b : Cocharacter E n => b.2 τ k) (h a)
    by_cases hτ : CMPerm.crosses G τ
    · simp only [a, weylAct, cocharPullback, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
        hτ, ite_true, zero_sub, neg_inj] at he
      simp only [cocharIndexPerm, hτ, ite_true, Fin.revPerm_apply]
      apply Fin.ext
      exact_mod_cast he.symm
    · simpa [a, weylAct, cocharPullback, cocharIndexPerm, hτ, Fin.ext_iff] using he.symm
  · intro h a
    refine Prod.ext rfl (funext fun τ => funext fun k => ?_)
    have he := h τ k
    by_cases hτ : CMPerm.crosses G τ <;>
      simp [weylAct, cocharPullback, cocharIndexPerm, hτ] at he ⊢ <;> rw [he]

private theorem sort_neg_reverse_complement (f : Fin n → ℤ) (m : ℤ) :
    Tuple.sort (fun i => -(m - f i.rev)) =
      Fin.revPerm.trans ((Tuple.sort (fun i => -f i)).trans Fin.revPerm) := by
  symm
  apply Tuple.eq_sort_iff.mpr
  let s := Tuple.sort (fun i => -f i)
  have hs : Monotone ((fun i => -f i) ∘ s) := Tuple.monotone_sort _
  have ht := (Tuple.eq_sort_iff (f := fun i => -f i) (σ := s)).mp rfl
  refine ⟨fun i j hij => ?_, fun i j hij heq => ?_⟩
  · have h := hs (Fin.rev_le_rev.mpr hij)
    change -(f (s j.rev)) ≤ -(f (s i.rev)) at h
    simp only [Function.comp_apply, Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_rev]
    change -(m - f (s i.rev)) ≤ -(m - f (s j.rev))
    omega
  · have he : -f (s j.rev) = -f (s i.rev) := by
      simp only [Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_rev] at heq
      change -(m - f (s i.rev)) = -(m - f (s j.rev)) at heq
      omega
    exact Fin.rev_lt_rev.mpr (ht.2 _ _ (Fin.rev_lt_rev.mpr hij) he)

/-- Sort each tuple in decreasing order, using the index to break ties. -/
def dominantSortingWeyl (a : Cocharacter E n) : (E →+* ℝ) → Equiv.Perm (Fin n) :=
  fun τ => (Tuple.sort (fun k => -a.2 τ k)).symm

theorem dominantSortingWeyl_dominant (a : Cocharacter E n) :
    IsDominantCocharacter (weylAct (dominantSortingWeyl a) a) := by
  intro τ i j hij
  have h := Tuple.monotone_sort (fun k => -a.2 τ k) hij
  change a.2 τ (Tuple.sort (fun k => -a.2 τ k) j) ≤
    a.2 τ (Tuple.sort (fun k => -a.2 τ k) i)
  exact neg_le_neg_iff.mp h

theorem dominantSortingWeyl_galoisFixed {G : CMPerm (E →+* ℝ)} {a : Cocharacter E n}
    (ha : cocharPullback n G a = a) :
    IsGaloisFixedWeylElement G (dominantSortingWeyl a) := by
  rw [isGaloisFixedWeylElement_iff]
  intro τ k
  have he := fun j => congrArg (fun b : Cocharacter E n => b.2 τ j) ha
  by_cases hτ : CMPerm.crosses G τ
  · have h : a.2 τ = fun j => a.1 - a.2 (CMPerm.base G τ) j.rev := by
      funext j
      simpa [cocharPullback, hτ] using (he j).symm
    simp only [cocharIndexPerm, hτ, ite_true, dominantSortingWeyl, Equiv.symm_symm,
      Fin.revPerm_apply]
    rw [h, sort_neg_reverse_complement]
    simp
  · have h : a.2 τ = a.2 (CMPerm.base G τ) := by
      funext j
      simpa [cocharPullback, hτ] using (he j).symm
    simp [cocharIndexPerm, hτ, dominantSortingWeyl, h]

theorem weylAct_galoisFixed {G : CMPerm (E →+* ℝ)}
    {w : (E →+* ℝ) → Equiv.Perm (Fin n)} {a : Cocharacter E n}
    (hw : IsGaloisFixedWeylElement G w) (ha : cocharPullback n G a = a) :
    cocharPullback n G (weylAct w a) = weylAct w a := by
  rw [← hw a, ha]

/-- Every fixed cocharacter has a dominant representative under the relative Weyl group. -/
theorem exists_weylAct_dominant {G : CMPerm (E →+* ℝ)} {a : Cocharacter E n}
    (ha : cocharPullback n G a = a) :
    ∃ w, IsGaloisFixedWeylElement G w ∧ IsDominantCocharacter (weylAct w a) ∧
      cocharPullback n G (weylAct w a) = weylAct w a :=
  ⟨dominantSortingWeyl a, dominantSortingWeyl_galoisFixed ha, dominantSortingWeyl_dominant a,
    weylAct_galoisFixed (dominantSortingWeyl_galoisFixed ha) ha⟩

/-- There is at most one dominant cocharacter in an absolute Weyl orbit. -/
theorem weylAct_eq_of_dominant {a : Cocharacter E n}
    {w : (E →+* ℝ) → Equiv.Perm (Fin n)} (ha : IsDominantCocharacter a)
    (hwa : IsDominantCocharacter (weylAct w a)) :
    weylAct w a = a := by
  refine Prod.ext rfl (funext fun τ => ?_)
  exact Tuple.unique_antitone (σ := (w τ).symm) (τ := Equiv.refl _) (hwa τ) (ha τ)

end Langlands.Shimura.KottwitzLocal
