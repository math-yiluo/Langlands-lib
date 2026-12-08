import Langlands.Group.GL.PermutationInversionCancellation
import Langlands.Global.GeneralLinearResidualEqualityTranspositionScalar
import Langlands.Group.GL.PermutationInversionComposition

/-! # Completed scalars for block permutations

The scalar product over inversions respects length-additive composition with
transported parameters. For a transposition of two equal coordinates with the same
cuspidal label, reciprocal factors from intermediate coordinates leave the self-pair
scalar at zero.
-/

noncomputable section

open Langlands.GeneralLinear
open Finset

set_option autoImplicit false

namespace Langlands.Global.GeneralLinearResidual

variable {n : ℕ}

private theorem mem_permutationInversions_swap_iff {i j a b : Fin n} (hij : i < j) :
    (a, b) ∈ permutationInversions n (Equiv.swap i j) ↔
      (a = i ∧ b = j) ∨ (a = i ∧ i < b ∧ b < j) ∨ (b = j ∧ i < a ∧ a < j) := by
  rw [mem_permutationInversions_iff]
  simp only [Equiv.swap_apply_def]
  split_ifs <;> omega

private theorem prod_permutationInversions_swap {A : Type*} [CommMonoid A]
    {i j : Fin n} (hij : i < j) (f : Fin n × Fin n → A) :
    (∏ p ∈ permutationInversions n (Equiv.swap i j), f p) =
      f (i, j) * ∏ k ∈ Ioo i j, f (i, k) * f (k, j) := by
  let l : Fin n ↪ Fin n × Fin n := ⟨fun k => (i, k), fun _ _ h => congrArg Prod.snd h⟩
  let r : Fin n ↪ Fin n × Fin n := ⟨fun k => (k, j), fun _ _ h => congrArg Prod.fst h⟩
  have hl (a b : Fin n) : (a, b) ∈ (Ioo i j).map l ↔ a = i ∧ i < b ∧ b < j := by
    rw [mem_map]
    constructor
    · rintro ⟨k, hk, h⟩
      change (i, k) = (a, b) at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨rfl, mem_Ioo.mp hk⟩
    · rintro ⟨rfl, hb⟩
      exact ⟨b, mem_Ioo.mpr hb, rfl⟩
  have hr (a b : Fin n) : (a, b) ∈ (Ioo i j).map r ↔ b = j ∧ i < a ∧ a < j := by
    rw [mem_map]
    constructor
    · rintro ⟨k, hk, h⟩
      change (k, j) = (a, b) at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨rfl, mem_Ioo.mp hk⟩
    · rintro ⟨rfl, ha⟩
      exact ⟨a, mem_Ioo.mpr ha, rfl⟩
  have hset : permutationInversions n (Equiv.swap i j) =
      insert (i, j) ((Ioo i j).map l ∪ (Ioo i j).map r) := by
    ext ⟨a, b⟩
    simp only [mem_insert, mem_union, Prod.mk.injEq, hl, hr]
    exact mem_permutationInversions_swap_iff hij
  have hd : Disjoint ((Ioo i j).map l) ((Ioo i j).map r) := by
    refine disjoint_left.mpr ?_
    rintro ⟨a, b⟩ ha hb
    exact ((hl a b).mp ha).2.2.ne ((hr a b).mp hb).1
  have hnot : (i, j) ∉ (Ioo i j).map l ∪ (Ioo i j).map r := by
    simp [hl, hr]
  rw [hset, prod_insert hnot, prod_union hd, prod_map, prod_map, ← prod_mul_distrib]
  rfl

variable {B : Type*}

/-- The completed scalar of a block permutation, with blocks read in source order. -/
def blockWeylNormalizingScalar (Λ E : B → B → ℂ → ℂ) (d : Fin n → B)
    (w : Equiv.Perm (Fin n)) (s : Fin n → ℂ) : ℂ :=
  ∏ p ∈ permutationInversions n w,
    rankOneNormalizingScalar (Λ (d p.1) (d p.2)) (E (d p.1) (d p.2)) (s p.1 - s p.2)

/-- In a length-additive composition, the left factor acts on the labels and parameters
transported by the right factor. -/
theorem blockWeylNormalizingScalar_mul_of_length_additive
    (Λ E : B → B → ℂ → ℂ) (d : Fin n → B) (s : Fin n → ℂ)
    (u v : Equiv.Perm (Fin n))
    (hlen : permutationInversionCount n (u * v) =
      permutationInversionCount n u + permutationInversionCount n v) :
    blockWeylNormalizingScalar Λ E d (u * v) s =
      blockWeylNormalizingScalar Λ E d v s *
        blockWeylNormalizingScalar Λ E (d ∘ v.symm) u (s ∘ v.symm) := by
  exact prod_permutationInversions_mul_of_length_additive u v hlen _

/-- The scalar composition without a length condition uses reciprocal rank-one factors
on the pairs whose inversions cancel. -/
theorem blockWeylNormalizingScalar_mul_of_cancelled_pairs
    (Λ E : B → B → ℂ → ℂ) (d : Fin n → B) (s : Fin n → ℂ)
    (u v : Equiv.Perm (Fin n))
    (hOpp : ∀ i j : Fin n, i < j → v j < v i → u (v i) < u (v j) →
      rankOneNormalizingScalar (Λ (d i) (d j)) (E (d i) (d j)) (s i - s j) *
        rankOneNormalizingScalar (Λ (d j) (d i)) (E (d j) (d i)) (s j - s i) = 1) :
    blockWeylNormalizingScalar Λ E d (u * v) s =
      blockWeylNormalizingScalar Λ E d v s *
        blockWeylNormalizingScalar Λ E (d ∘ v.symm) u (s ∘ v.symm) := by
  exact prod_permutationInversions_mul_of_cancelled_pairs u v _ hOpp

/-- At two equal parameters of the same cuspidal label, the transposition scalar is `-1`
if the self-pair factor at zero is `-1` and the opposite rank-one factors for intermediate
coordinates are reciprocal. -/
theorem blockWeylNormalizingScalar_swap_eq_neg_one
    (Λ E : B → B → ℂ → ℂ) (d : Fin n → B) (s : Fin n → ℂ)
    {i j : Fin n} (hij : i < j) (hd : d i = d j) (hs : s i = s j)
    (hSelf : rankOneNormalizingScalar (Λ (d i) (d i)) (E (d i) (d i)) 0 = -1)
    (hOpp : ∀ k ∈ Ioo i j,
      rankOneNormalizingScalar (Λ (d i) (d k)) (E (d i) (d k)) (s i - s k) *
        rankOneNormalizingScalar (Λ (d k) (d i)) (E (d k) (d i)) (-(s i - s k)) = 1) :
    blockWeylNormalizingScalar Λ E d (Equiv.swap i j) s = -1 := by
  unfold blockWeylNormalizingScalar
  rw [prod_permutationInversions_swap hij]
  exact transpositionScalar_eq_neg_one_of_eq d s
    (fun a b => rankOneNormalizingScalar (Λ a b) (E a b)) hd hs (Ioo i j) hSelf hOpp

private theorem comp_swap_symm_of_eq {C : Type*} (q : Fin n → C) {i j : Fin n}
    (hq : q i = q j) : q ∘ (Equiv.swap i j).symm = q := by
  funext k
  simp only [Function.comp_apply, Equiv.symm_swap, Equiv.swap_apply_def]
  split_ifs with hki hkj
  · simpa only [hki] using hq.symm
  · simpa only [hkj] using hq
  · rfl

/-- On the equality locus, right composition by the transposition negates the
Weyl scalar. The reciprocity hypothesis concerns the inversions of the transposition. -/
theorem blockWeylNormalizingScalar_mul_swap_eq_neg
    (Λ E : B → B → ℂ → ℂ) (d : Fin n → B) (s : Fin n → ℂ)
    (w : Equiv.Perm (Fin n)) {i j : Fin n} (hij : i < j)
    (hd : d i = d j) (hs : s i = s j)
    (hSelf : rankOneNormalizingScalar (Λ (d i) (d i)) (E (d i) (d i)) 0 = -1)
    (hOpp : ∀ a b : Fin n, a < b → Equiv.swap i j b < Equiv.swap i j a →
      rankOneNormalizingScalar (Λ (d a) (d b)) (E (d a) (d b)) (s a - s b) *
        rankOneNormalizingScalar (Λ (d b) (d a)) (E (d b) (d a)) (s b - s a) = 1) :
    blockWeylNormalizingScalar Λ E d (w * Equiv.swap i j) s =
      -blockWeylNormalizingScalar Λ E d w s := by
  have hcompose := blockWeylNormalizingScalar_mul_of_cancelled_pairs Λ E d s w
    (Equiv.swap i j) fun a b hab hswap _ => hOpp a b hab hswap
  have hswap := blockWeylNormalizingScalar_swap_eq_neg_one Λ E d s hij hd hs hSelf
    (fun k hk => by
      obtain ⟨hik, hkj⟩ := mem_Ioo.mp hk
      have h : Equiv.swap i j k < Equiv.swap i j i := by
        rw [Equiv.swap_apply_of_ne_of_ne hik.ne' hkj.ne, Equiv.swap_apply_left]
        exact hkj
      simpa only [neg_sub] using hOpp i k hik h)
  rw [hcompose, hswap, comp_swap_symm_of_eq d hd, comp_swap_symm_of_eq s hs, neg_one_mul]

end Langlands.Global.GeneralLinearResidual
