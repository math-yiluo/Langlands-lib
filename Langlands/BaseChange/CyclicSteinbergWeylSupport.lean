import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Data.Fin.Rev
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Preorder.Finite

/-!
# Weyl permutations in Waldspurger V.6

Index the same coordinates by `r` rows of length `m` and by `m` column
blocks of length `r`. For permutations increasing on each row, the
ones that meet a column block twice in a row meet it at adjacent
positions. Reversing the rows in the permutations with no such repetition
gives the coset `W_L u` used in the trace calculation.
-/

namespace Langlands.BaseChange

namespace CyclicSteinbergWeylSupport

variable {r m : ℕ}

/-- Column coordinates in the rank `r * m` index set. -/
def columnEquiv (r m : ℕ) : Fin m × Fin r ≃ Fin (r * m) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm m r))

/-- The first coordinate in the column grid of the image of `(h, k)` in the row grid. -/
def imageColumn (w : Equiv.Perm (Fin (r * m))) (h : Fin r) (k : Fin m) : Fin m :=
  ((columnEquiv r m).symm (w (finProdFinEquiv (h, k)))).1

/-- The Weyl subgroup of the Levi with `m` blocks of size `r`. -/
def columnWeylSubgroup (r m : ℕ) : Subgroup (Equiv.Perm (Fin (r * m))) where
  carrier := {w | ∀ x, ((columnEquiv r m).symm (w x)).1 = ((columnEquiv r m).symm x).1}
  one_mem' := fun _ => rfl
  mul_mem' {w z} hw hz := fun x => (hw (z x)).trans (hz x)
  inv_mem' {w} hw := fun x => by
    change ((columnEquiv r m).symm (w.symm x)).1 = ((columnEquiv r m).symm x).1
    simpa only [Equiv.apply_symm_apply] using (hw (w.symm x)).symm

/-- The permutation `v` reversing the coordinates in each row. -/
def reverseRows (r m : ℕ) : Equiv.Perm (Fin (r * m)) :=
  finProdFinEquiv.symm.trans ((Equiv.prodCongr (Equiv.refl _) Fin.revPerm).trans finProdFinEquiv)

/-- The permutation `u` of V.6, sending `(h, k)` in row coordinates to
`(m - 1 - k, h)` in column coordinates. -/
def interleaveRows (r m : ℕ) : Equiv.Perm (Fin (r * m)) :=
  finProdFinEquiv.symm.trans ((Equiv.prodCongr (Equiv.refl _) Fin.revPerm).trans
    ((Equiv.prodComm _ _).trans (columnEquiv r m)))

/-- A permutation of entire rows preserving the position within each row. -/
def permuteRows (m : ℕ) (a : Equiv.Perm (Fin r)) : Equiv.Perm (Fin (r * m)) :=
  finProdFinEquiv.symm.trans ((Equiv.prodCongr a (Equiv.refl _)).trans finProdFinEquiv)

@[simp]
theorem reverseRows_apply (h : Fin r) (k : Fin m) :
    reverseRows r m (finProdFinEquiv (h, k)) = finProdFinEquiv (h, k.rev) := by
  simp [reverseRows]

@[simp]
theorem interleaveRows_apply (h : Fin r) (k : Fin m) :
    interleaveRows r m (finProdFinEquiv (h, k)) = columnEquiv r m (k.rev, h) := by
  simp [interleaveRows]

@[simp]
theorem interleaveRows_inv_apply (k : Fin m) (h : Fin r) :
    (interleaveRows r m)⁻¹ (columnEquiv r m (k, h)) = finProdFinEquiv (h, k.rev) := by
  apply (interleaveRows r m).injective
  simp

@[simp]
theorem permuteRows_apply (a : Equiv.Perm (Fin r)) (h : Fin r) (k : Fin m) :
    permuteRows m a (finProdFinEquiv (h, k)) = finProdFinEquiv (a h, k) := by
  simp [permuteRows]

private theorem lt_of_column_lt {x y : Fin (r * m)}
    (h : ((columnEquiv r m).symm x).1 < ((columnEquiv r m).symm y).1) : x < y := by
  obtain ⟨x, rfl⟩ := (columnEquiv r m).surjective x
  obtain ⟨y, rfl⟩ := (columnEquiv r m).surjective y
  simp only [Equiv.symm_apply_apply] at h
  change (x.2 : ℕ) + r * (x.1 : ℕ) < (y.2 : ℕ) + r * (y.1 : ℕ)
  calc
    (x.2 : ℕ) + r * (x.1 : ℕ) < r * ((x.1 : ℕ) + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      simpa only [Nat.add_comm r] using Nat.add_lt_add_right x.2.isLt (r * (x.1 : ℕ))
    _ ≤ r * (y.1 : ℕ) := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt h)
    _ ≤ (y.2 : ℕ) + r * (y.1 : ℕ) := Nat.le_add_left _ _

private theorem monotone_imageColumn (w : Equiv.Perm (Fin (r * m))) (h : Fin r)
    (hw : Monotone fun k : Fin m => w (finProdFinEquiv (h, k))) :
    Monotone (imageColumn w h) := by
  intro i j hij
  exact le_of_not_gt fun hji => (not_lt_of_ge (hw hij)) (lt_of_column_lt hji)

/-- A repeated column in an increasing row occurs at two adjacent positions. -/
theorem exists_adjacent_imageColumn_eq {b : ℕ} (w : Equiv.Perm (Fin (r * (b + 1))))
    (h : Fin r) (hw : StrictMono fun k : Fin (b + 1) => w (finProdFinEquiv (h, k)))
    (hrepeat : ¬Function.Injective (imageColumn w h)) :
    ∃ k : Fin b, imageColumn w h k.castSucc = imageColumn w h k.succ := by
  classical
  by_contra hnone
  apply hrepeat
  refine (Fin.strictMono_iff_lt_succ.mpr fun k => ?_).injective
  have hlt : k.castSucc < k.succ := Fin.castSucc_lt_succ
  have hle := monotone_imageColumn w h hw.monotone hlt.le
  exact lt_of_le_of_ne hle fun hk => hnone ⟨k, hk⟩

/-- The row-increasing permutations with no repeated columns are exactly
those whose right product by `v` lies in `W_L u`. -/
theorem rowIncreasing_no_repeatedColumn_iff (w : Equiv.Perm (Fin (r * m))) :
    ((∀ h : Fin r, StrictMono fun k : Fin m => w (finProdFinEquiv (h, k))) ∧
      ∀ h : Fin r, Function.Injective (imageColumn w h)) ↔
      ∃ l ∈ columnWeylSubgroup r m, w * reverseRows r m = l * interleaveRows r m := by
  constructor
  · rintro ⟨hw, hinj⟩
    have hcolumn (h : Fin r) (k : Fin m) : imageColumn w h k = k :=
      ((monotone_imageColumn w h (hw h).monotone).strictMono_of_injective (hinj h)).apply_eq
    refine ⟨w * reverseRows r m * (interleaveRows r m)⁻¹, ?_, by simp [mul_assoc]⟩
    change ∀ x, ((columnEquiv r m).symm
      ((w * reverseRows r m * (interleaveRows r m)⁻¹) x)).1 = ((columnEquiv r m).symm x).1
    intro x
    obtain ⟨⟨k, h⟩, rfl⟩ := (columnEquiv r m).surjective x
    simpa only [Equiv.Perm.mul_apply, interleaveRows_inv_apply, reverseRows_apply,
      Fin.rev_rev, Equiv.symm_apply_apply, imageColumn] using hcolumn h k
  · rintro ⟨l, hl, hwl⟩
    have hcolumn (h : Fin r) (k : Fin m) : imageColumn w h k = k := by
      have hpoint := DFunLike.congr_fun hwl (finProdFinEquiv (h, k.rev))
      simp only [Equiv.Perm.mul_apply, reverseRows_apply, Fin.rev_rev, interleaveRows_apply]
        at hpoint
      change ((columnEquiv r m).symm (w (finProdFinEquiv (h, k)))).1 = k
      rw [hpoint]
      exact (hl (columnEquiv r m (k, h))).trans (by simp)
    refine ⟨fun h i j hij => ?_, fun h i j hij => ?_⟩
    · apply lt_of_column_lt
      change imageColumn w h i < imageColumn w h j
      rwa [hcolumn h i, hcolumn h j]
    · rwa [hcolumn h i, hcolumn h j] at hij

/-- Conjugation by `u` sends a permutation of the rows into `W_L`. -/
theorem interleaveRows_conj_permuteRows_mem (a : Equiv.Perm (Fin r)) :
    interleaveRows r m * permuteRows m a * (interleaveRows r m)⁻¹ ∈ columnWeylSubgroup r m := by
  change ∀ x, ((columnEquiv r m).symm
    ((interleaveRows r m * permuteRows m a * (interleaveRows r m)⁻¹) x)).1 =
      ((columnEquiv r m).symm x).1
  intro x
  obtain ⟨⟨k, h⟩, rfl⟩ := (columnEquiv r m).surjective x
  simp only [Equiv.Perm.mul_apply, interleaveRows_inv_apply, permuteRows_apply,
    interleaveRows_apply, Fin.rev_rev, Equiv.symm_apply_apply]

end CyclicSteinbergWeylSupport

open CyclicSteinbergWeylSupport

/-- The permutation assertions used to restrict and reindex the diagonal sum
in the proof of Waldspurger V.6. -/
def CyclicSteinbergWeylSupportStatement : Prop :=
  (∀ (r b : ℕ) (w : Equiv.Perm (Fin (r * (b + 1)))) (h : Fin r),
    (StrictMono fun k : Fin (b + 1) => w (finProdFinEquiv (h, k))) →
    (¬Function.Injective (imageColumn w h)) →
    ∃ k : Fin b, imageColumn w h k.castSucc = imageColumn w h k.succ) ∧
  (∀ (r m : ℕ) (w : Equiv.Perm (Fin (r * m))),
    ((∀ h : Fin r, StrictMono fun k : Fin m => w (finProdFinEquiv (h, k))) ∧
      ∀ h : Fin r, Function.Injective (imageColumn w h)) ↔
      ∃ l ∈ columnWeylSubgroup r m, w * reverseRows r m = l * interleaveRows r m) ∧
  (∀ (r m : ℕ) (a : Equiv.Perm (Fin r)),
    interleaveRows r m * permuteRows m a * (interleaveRows r m)⁻¹ ∈ columnWeylSubgroup r m)

theorem cyclicSteinbergWeylSupport : CyclicSteinbergWeylSupportStatement :=
  ⟨fun _ _ => exists_adjacent_imageColumn_eq, fun _ _ => rowIncreasing_no_repeatedColumn_iff,
    fun _ _ => interleaveRows_conj_permuteRows_mem⟩

end Langlands.BaseChange
