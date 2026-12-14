import Langlands.Representation.RealReductive.ZuckermanPairedEnumeration
import Langlands.Representation.RealReductive.BlattnerPartitionCancellation

/-! # Cancellation of compact root factors in the signature criterion -/

noncomputable section
set_option autoImplicit false

namespace Langlands.RealReductive.Zuckerman.CochainFamily

variable {I A : Type*} [AddCommGroup A] (α : I → A) (c : ℤ) (f : A → ℤ)

/-- The product of operators sending `f x` to `f x + c * f (x - α i)`. -/
def backwardProduct : List I → A → ℤ
  | [], x => f x
  | i :: l, x => backwardProduct l x + c * backwardProduct l (x - α i)

/-- Product of forward differences in the listed directions. -/
def forwardProduct : List I → A → ℤ
  | [], x => f x
  | i :: l, x => forwardProduct l (x + α i) - forwardProduct l x

private theorem forward_step (l : List I) (y x : A) :
    forwardProduct α (fun z => f z + c * f (z - y)) l x =
      forwardProduct α f l x + c * forwardProduct α f l (x - y) := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    rw [forwardProduct, ih, ih, forwardProduct, forwardProduct, sub_add_eq_add_sub x y (α i)]
    ring

theorem pairedEuler_factor (l : List I) (x : A) :
    pairedEuler α f l x = forwardProduct α (backwardProduct α (-1) f l) l x := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    rw [pairedEuler, ih, ih, ih, forwardProduct]
    change _ = forwardProduct α (fun z => backwardProduct α (-1) f l z + (-1) *
      backwardProduct α (-1) f l (z - α i)) l (x + α i) -
      forwardProduct α (fun z => backwardProduct α (-1) f l z + (-1) *
      backwardProduct α (-1) f l (z - α i)) l x
    rw [forward_step, forward_step, add_sub_cancel_right]
    ring

theorem pairedDifference_factor (l : List I) (x : A) :
    pairedDifference α f l x = forwardProduct α (backwardProduct α 1 f l) l x := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    rw [pairedDifference, ih, ih, forwardProduct]
    change _ = forwardProduct α (fun z => backwardProduct α 1 f l z + 1 *
      backwardProduct α 1 f l (z - α i)) l (x + α i) -
      forwardProduct α (fun z => backwardProduct α 1 f l z + 1 *
      backwardProduct α 1 f l (z - α i)) l x
    rw [forward_step, forward_step, add_sub_cancel_right]
    ring

/-- Equality of the two compact denominator products gives the signature
comparison at every starting weight. -/
theorem pairedEuler_eq_pairedDifference (d n : A → ℤ) (l : List I)
    (h : backwardProduct α (-1) d l = backwardProduct α 1 n l) (x : A) :
    pairedEuler α d l x = pairedDifference α n l x := by
  rw [pairedEuler_factor, pairedDifference_factor, h]

theorem backwardProduct_map {J : Type*} (g : J → I) (l : List J) (x : A) :
    backwardProduct α c f (l.map g) x = backwardProduct (α ∘ g) c f l x := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih => rw [List.map_cons, backwardProduct, backwardProduct, ih, ih]; rfl

theorem backwardProduct_pull {M : Type*} [AddCommGroup M] (p : M →+ A) (β : I → M)
    (l : List I) (x : M) :
    backwardProduct (p ∘ β) c f l (p x) = backwardProduct β c (f ∘ p) l x := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih => rw [backwardProduct, backwardProduct, Function.comp_apply, ← map_sub, ih, ih]

theorem backwardProduct_translate (b : A) (l : List I) (x : A) :
    backwardProduct α c (fun y => f (y - b)) l x = backwardProduct α c f l (x - b) := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih => rw [backwardProduct, backwardProduct, ih, ih, sub_right_comm]

theorem backwardProduct_append (l r : List I) :
    backwardProduct α c f (l ++ r) = backwardProduct α c (backwardProduct α c f r) l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    funext x
    rw [List.cons_append, backwardProduct, backwardProduct, ih]

/-- Ordinary compact factors remove the corresponding roots from the partition count. -/
theorem backwardProduct_partitions {P : Set A} (p : A →+ ℝ) (hp : ∀ a ∈ P, 0 < p a)
    (hP : P.Finite) (l : List A) (hl : l.Nodup) (hs : ∀ a ∈ l, a ∈ P) (x : A) :
    backwardProduct id (-1) (fun y => Nat.card (Partitions P y)) l x =
      Nat.card (Partitions (P \ {a | a ∈ l}) x) := by
  induction l generalizing x with
  | nil => simp [backwardProduct]
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hl
    have ht := fun b hb => hs b (List.mem_cons_of_mem _ hb)
    have he : P \ {b | b ∈ a :: l} = (P \ {b | b ∈ l}) \ {a} := by
      ext b
      simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff, List.mem_cons]
      tauto
    rw [backwardProduct, ih hl ht, ih hl ht, neg_one_mul, ← sub_eq_add_neg, he]
    exact card_partitions_remove p (fun b h => hp b h.1) (hP.subset Set.sdiff_subset)
      a ⟨hs a (by simp), ha⟩ x

/-- Positive backward shifts preserve a lower bound for the support. -/
theorem backwardProduct_zero_below (p : A →+ ℝ) (b : ℝ) (hf : ∀ x, p x < b → f x = 0)
    (l : List I) (hl : ∀ i ∈ l, 0 < p (α i)) (x : A) (hx : p x < b) :
    backwardProduct α c f l x = 0 := by
  induction l generalizing x with
  | nil => exact hf x hx
  | cons i l ih =>
    have ht := fun j hj => hl j (List.mem_cons_of_mem _ hj)
    have hp := hl i (by simp)
    rw [backwardProduct, ih ht x hx, ih ht _ (by rw [map_sub]; linarith), mul_zero, add_zero]

/-- On functions supported above a lower bound, a product of ordinary
backward differences in positive directions is injective. -/
theorem backwardProduct_cancel (g : A → ℤ) (p : A →+ ℝ) (b : ℝ)
    (hf : ∀ x, p x < b → f x = 0) (hg : ∀ x, p x < b → g x = 0)
    (l : List I) (hl : ∀ i ∈ l, 0 < p (α i))
    (h : backwardProduct α (-1) f l = backwardProduct α (-1) g l) : f = g := by
  induction l with
  | nil => exact h
  | cons i l ih =>
    have ht := fun j hj => hl j (List.mem_cons_of_mem _ hj)
    have hp := hl i (by simp)
    apply ih ht
    funext x
    let F := backwardProduct α (-1) f l
    let G := backwardProduct α (-1) g l
    have hs (y : A) : F y - G y = F (y - α i) - G (y - α i) := by
      have he := congrFun h y
      rw [backwardProduct, backwardProduct, neg_one_mul, neg_one_mul] at he
      unfold F G
      linarith
    have he (n : ℕ) : F x - G x = F (x - n • α i) - G (x - n • α i) := by
      induction n with
      | zero => simp
      | succ n ih => rw [ih, hs (x - n • α i), succ_nsmul, sub_sub]
    obtain ⟨n, hn⟩ := exists_nat_gt ((p x - b) / p (α i))
    have hlt : p (x - n • α i) < b := by
      rw [map_sub, map_nsmul, nsmul_eq_mul]
      linarith [(div_lt_iff₀ hp).mp hn]
    apply sub_eq_zero.mp
    rw [he n, show F (x - n • α i) = 0 from backwardProduct_zero_below α (-1) f p b hf l ht _ hlt,
      show G (x - n • α i) = 0 from backwardProduct_zero_below α (-1) g p b hg l ht _ hlt,
      sub_zero]

end Langlands.RealReductive.Zuckerman.CochainFamily
