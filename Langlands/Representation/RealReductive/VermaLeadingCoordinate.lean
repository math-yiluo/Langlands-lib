import Langlands.Algebra.HarishChandra.CartanVermaModule
import Langlands.Algebra.OrderedPBWSpanning

/-! # Leading coordinates of words in the mirror Verma quotient -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Algebra.HarishChandra.SortedWeightBasis

open Langlands.Algebra.UniversalEnveloping Module

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L} {X : H}
  (B : SortedWeightBasis H X) (hab : IsLieAbelian H) (ν : H →ₗ[ℂ] ℂ)

local notation "U" => UniversalEnvelopingAlgebra ℂ L
local notation "Q" => vermaIdeal H X (-ν)
local notation "Z" => B.highestWeightVermaBasis hab ν

/-- The PBW coordinate of a class, pulled back to the enveloping algebra. -/
def vermaCoordinate (e : B.NegativeExponents) : U →ₗ[ℂ] ℂ :=
  ((Z).coord e).comp (Q).mkQ

private theorem word_count_sum {n : ℕ} (w : List (Fin n)) :
    ∑ i, w.count i = w.length := by
  rw [← List.sum_toFinset_count_eq_length w]
  exact (Finset.sum_subset (Finset.subset_univ _) (fun i _ h =>
    List.count_eq_zero_of_not_mem (mt List.mem_toFinset.mpr h))).symm

private theorem ordered_coordinate (e : B.NegativeExponents) (a : Fin B.n → ℕ)
    (hle : (∑ i, a i) ≤ ∑ i, e.val i) :
    B.vermaCoordinate hab ν e (orderedPBWMonomial B.b a) = if a = e.val then 1 else 0 := by
  classical
  by_cases he : a = e.val
  · subst a
    rw [vermaCoordinate, LinearMap.comp_apply, ← B.highestWeightVermaBasis_apply hab ν,
      Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_same, ite_eq_left rfl]
  rw [ite_eq_right he]
  let P := vermaProjection B.b B.w X (B.param (-ν))
  have hP (x : U) : (Q).mkQ x = (Q).mkQ (P x) := by
    rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    rw [← B.basisVermaIdeal_eq hab]
    exact sub_vermaProjection_mem B.b B.w B.lie_eq X (B.param (-ν)) B.zero B.antitone x
  let f : B.NegativeExponents := ⟨fun i => if realWeight B.w X i < 0 then a i else 0,
    fun i hi => Classical.byContradiction fun h => hi (ite_eq_right h)⟩
  have hf : f ≠ e := by
    intro h
    have hfa (i : Fin B.n) : e.val i ≤ a i := by
      rw [← h]
      simp only [f]
      split <;> simp
    obtain ⟨i, hi⟩ := Function.ne_iff.mp he
    exact hle.not_gt (Finset.sum_lt_sum (fun j _ => hfa j)
      ⟨i, Finset.mem_univ _, lt_of_le_of_ne (hfa i) hi.symm⟩)
  rw [vermaCoordinate, LinearMap.comp_apply, hP]
  unfold P
  rw [vermaProjection_monomial, vermaProjectionValue]
  split
  · simp
  · rw [map_smul, map_smul]
    change _ • (Z).coord e ((Q).mkQ (orderedPBWMonomial B.b f.val)) = 0
    rw [← B.highestWeightVermaBasis_apply hab ν, Basis.coord_apply, Basis.repr_self,
      Finsupp.single_eq_of_ne hf.symm, smul_zero]

/-- At or above the length of a word, its only possible nonzero coordinate is
its full exponent vector. Reordering contributes only shorter commutator terms. -/
theorem vermaCoordinate_word (e : B.NegativeExponents) (w : List (Fin B.n))
    (hle : w.length ≤ ∑ i, e.val i) :
    B.vermaCoordinate hab ν e (basisWord B.b w) =
      if (fun i => w.count i) = e.val then 1 else 0 := by
  induction w using (List.Shortlex.wf (wellFounded_lt (α := Fin B.n))).induction with
  | h w ih =>
    by_cases hw : w.Pairwise (· ≤ ·)
    · have heval : basisWord B.b w = orderedPBWMonomial B.b (fun i => w.count i) := by
        conv_lhs => rw [pairwise_eq_exponentWord w hw]
        exact exponentWord_product B.b _
      rw [heval]
      exact B.ordered_coordinate hab ν e _ (by rw [word_count_sum]; exact hle)
    obtain ⟨a, i, j, c, rfl, hji⟩ := exists_adjacent_inversion w hw
    have hc : (fun k => (a ++ j :: i :: c).count k) = (fun k => (a ++ i :: j :: c).count k) :=
      funext fun _ => (List.Perm.append_left a (List.Perm.swap i j c)).count_eq _
    rw [basisWord_adjacent_swap, map_add, map_sum,
      ih _ (shortlex_adjacent_swap a i j c hji) (by simpa using hle), hc]
    refine add_eq_left.mpr (Finset.sum_eq_zero ?_)
    intro l _
    have hl : (a ++ l :: c).length < (a ++ i :: j :: c).length := by simp
    have hne : (fun k => (a ++ l :: c).count k) ≠ e.val := by
      intro he
      have heq := word_count_sum (a ++ l :: c)
      rw [← he] at hle
      exact hl.not_ge (hle.trans_eq heq)
    rw [map_smul, ih _ (List.Shortlex.of_length_lt hl) (hl.le.trans hle),
      ite_eq_right hne, smul_zero]

/-- In a strictly higher degree the action of a basis letter has coefficient
minus one for the incremented exponent and zero otherwise. -/
theorem vermaCoordinate_action (e f : B.NegativeExponents) (i : Fin B.n)
    (hlt : (∑ j, e.val j) < ∑ j, f.val j) :
    (Z).coord f (highestWeightVermaAction H X ν (UniversalEnvelopingAlgebra.ι ℂ (B.b i)) ((Z) e)) =
      if f.val = e.val + Pi.single i 1 then -1 else 0 := by
  let w := exponentWord e.val ++ [i]
  have hw : w.length ≤ ∑ j, f.val j := by
    have hl := word_count_sum (exponentWord e.val)
    simp only [exponentWord_count] at hl
    simp only [w, List.length_append, List.length_singleton, ← hl]
    exact hlt
  have he : basisWord B.b w = orderedPBWMonomial B.b e.val * UniversalEnvelopingAlgebra.ι ℂ (B.b i) := by
    rw [basisWord_append, show basisWord B.b (exponentWord e.val) = _ from exponentWord_product B.b _]
    simp
  have hc : (fun j => w.count j) = e.val + Pi.single i 1 := by
    funext j
    by_cases h : i = j <;> simp [w, exponentWord_count, h, eq_comm]
  rw [B.highestWeightVermaBasis_apply, highestWeightVermaAction_ι_mk, mul_neg, ← he,
    map_neg, map_neg]
  change -B.vermaCoordinate hab ν f (basisWord B.b w) = _
  rw [B.vermaCoordinate_word hab ν f w hw, hc]
  split <;> simp_all only [eq_comm, ↓reduceIte, neg_zero]

end Langlands.Algebra.HarishChandra.SortedWeightBasis
