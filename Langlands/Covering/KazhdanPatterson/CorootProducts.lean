import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Commute.Defs
import Mathlib.Data.List.OfFn

/-! # Multiplying descending products of simple coroot lifts -/

namespace Langlands.KazhdanPatterson

open scoped BigOperators

variable {r : ℕ} {U A W : Type*} [CommGroup A] [Monoid W]

/-- The simple coroot factors in decreasing index order. -/
def orderedCorootProduct (f : Fin r → U → W) (x : Fin r → U) : W :=
  (List.ofFn (fun i => f i (x i))).reverse.prod

private theorem orderedCorootProduct_succ (f : Fin (r + 1) → U → W) (x : Fin (r + 1) → U) :
    orderedCorootProduct f x =
      orderedCorootProduct (fun i : Fin r => f i.succ) (fun i => x i.succ) * f 0 (x 0) := by
  simp [orderedCorootProduct, List.ofFn_succ]

/-- The diagonal and neighboring factors in the product of two ordered coroot lifts. -/
def corootProductFactor (b : U → U → A) (x y : Fin r → U) : A :=
  ∏ i, b (x i) (y i) * (if h : (i : ℕ) + 1 < r then (b (x i) (y ⟨(i : ℕ) + 1, h⟩))⁻¹ else 1)

theorem corootProductFactor_succ (b : U → U → A) (x y : Fin (r + 1) → U) :
    corootProductFactor b x y =
      (b (x 0) (y 0) *
        (if h : 0 < r then (b (x 0) (y ⟨1, Nat.succ_lt_succ h⟩))⁻¹ else 1)) *
      corootProductFactor b (fun i : Fin r => x i.succ) (fun i => y i.succ) := by
  simp only [corootProductFactor]
  rw [Fin.prod_univ_succ]
  congr 1
  · simp only [Fin.val_zero, Nat.zero_add, Nat.succ_lt_succ_iff]
  · apply Finset.prod_congr rfl
    intro i _
    congr 1
    simp only [Fin.val_succ, Nat.succ_lt_succ_iff]
    split_ifs <;> rfl

private theorem move_past_reverse_prod (ι : A →* W) (central : ∀ a w, Commute (ι a) w)
    (m : W) (f : Fin r → W) (d : Fin r → A)
    (step : ∀ i, m * f i = ι (d i) * f i * m) :
    m * (List.ofFn f).reverse.prod = ι (∏ i, d i) * (List.ofFn f).reverse.prod * m := by
  induction r with
  | zero => simp
  | succ r ih =>
    let T := (List.ofFn fun i : Fin r => f i.succ).reverse.prod
    let D := ∏ i : Fin r, d i.succ
    have ht : m * T = ι D * T * m := ih _ _ (fun i => step i.succ)
    rw [List.ofFn_succ, List.reverse_cons, List.prod_append, List.prod_singleton,
      Fin.prod_univ_succ, map_mul]
    change m * (T * f 0) = (ι (d 0) * ι D) * (T * f 0) * m
    calc
      _ = (m * T) * f 0 := (mul_assoc _ _ _).symm
      _ = (ι D * T) * (m * f 0) := by rw [ht, mul_assoc]
      _ = (ι D * (T * ι (d 0))) * f 0 * m := by rw [step]; simp only [mul_assoc]
      _ = (ι D * ι (d 0)) * (T * f 0) * m := by
        rw [(central (d 0) T).eq.symm]
        simp only [mul_assoc]
      _ = _ := by rw [(central D (ι (d 0))).eq]

private theorem coroot_move_first (ι : A →* W) (central : ∀ a w, Commute (ι a) w)
    (b : U → U → A) (f : Fin (r + 1) → U → W) (x : U) (y : Fin (r + 1) → U)
    (adjacent : ∀ (i j : Fin (r + 1)), (i : ℕ) + 1 = j → ∀ a b',
      f i a * f j b' = ι ((b a b')⁻¹) * f j b' * f i a)
    (separated : ∀ (i j : Fin (r + 1)), (i : ℕ) + 1 < j → ∀ a b', Commute (f i a) (f j b')) :
    f 0 x * orderedCorootProduct (fun i : Fin r => f i.succ) (fun i => y i.succ) =
      ι (if h : 0 < r then (b x (y ⟨1, Nat.succ_lt_succ h⟩))⁻¹ else 1) *
        orderedCorootProduct (fun i : Fin r => f i.succ) (fun i => y i.succ) * f 0 x := by
  let d (j : Fin r) : A := if (j : ℕ) = 0 then (b x (y j.succ))⁻¹ else 1
  have hp : (∏ j, d j) = if h : 0 < r then (b x (y ⟨1, Nat.succ_lt_succ h⟩))⁻¹ else 1 := by
    cases r with
    | zero => simp
    | succ r =>
      rw [Fin.prod_univ_succ]
      simp [d]
  rw [← hp]
  apply move_past_reverse_prod ι central
  intro j
  by_cases hj : (j : ℕ) = 0
  · exact (adjacent 0 j.succ (by simpa) x (y j.succ)).trans (by simp [d, hj])
  · have h' : (↑(0 : Fin (r + 1)) : ℕ) + 1 < (j.succ : ℕ) := by simp; omega
    simpa [d, hj] using (separated 0 j.succ h' x (y j.succ)).eq

/-- Multiplying the ordered lifts uses a factor at each simple coroot and one
crossing factor for each neighboring pair of coroots. -/
theorem orderedCorootProduct_mul [Mul U] (ι : A →* W) (central : ∀ a w, Commute (ι a) w)
    (b : U → U → A) (f : Fin r → U → W) (x y : Fin r → U)
    (same : ∀ i a b', f i a * f i b' = ι (b a b') * f i (a * b'))
    (adjacent : ∀ (i j : Fin r), (i : ℕ) + 1 = j → ∀ a b',
      f i a * f j b' = ι ((b a b')⁻¹) * f j b' * f i a)
    (separated : ∀ (i j : Fin r), (i : ℕ) + 1 < j → ∀ a b', Commute (f i a) (f j b')) :
    orderedCorootProduct f x * orderedCorootProduct f y =
      ι (corootProductFactor b x y) * orderedCorootProduct f (fun i => x i * y i) := by
  induction r with
  | zero => simp [orderedCorootProduct, corootProductFactor]
  | succ r ih =>
    let f' : Fin r → U → W := fun i => f i.succ
    let x' : Fin r → U := fun i => x i.succ
    let y' : Fin r → U := fun i => y i.succ
    let X := orderedCorootProduct f' x'
    let Y := orderedCorootProduct f' y'
    let Z := orderedCorootProduct f' (fun i => x' i * y' i)
    let c := corootProductFactor b x' y'
    let a := if h : 0 < r then (b (x 0) (y ⟨1, Nat.succ_lt_succ h⟩))⁻¹ else 1
    let d := b (x 0) (y 0)
    have ht : X * Y = ι c * Z :=
      ih f' x' y' (fun i => same i.succ)
        (fun i j hij => adjacent i.succ j.succ (by simpa using congrArg Nat.succ hij))
        (fun i j hij => separated i.succ j.succ (by simpa using Nat.succ_lt_succ hij))
    have hm : f 0 (x 0) * Y = ι a * Y * f 0 (x 0) :=
      coroot_move_first ι central b f (x 0) y adjacent separated
    rw [orderedCorootProduct_succ f x, orderedCorootProduct_succ f y,
      orderedCorootProduct_succ f (fun i => x i * y i), corootProductFactor_succ]
    change (X * f 0 (x 0)) * (Y * f 0 (y 0)) =
      ι (d * a * c) * (Z * f 0 (x 0 * y 0))
    calc
      _ = X * (f 0 (x 0) * Y) * f 0 (y 0) := by simp only [mul_assoc]
      _ = X * (ι a * Y * f 0 (x 0)) * f 0 (y 0) := by rw [hm]
      _ = ι a * (X * Y) * (f 0 (x 0) * f 0 (y 0)) := by
        simp only [← mul_assoc, (central a X).eq.symm]
      _ = ι (a * c * d) * (Z * f 0 (x 0 * y 0)) := by
        rw [ht, same, map_mul, map_mul]
        calc
          _ = (ι a * ι c) * (Z * ι d) * f 0 (x 0 * y 0) := by simp only [mul_assoc, d]
          _ = _ := by rw [(central d Z).eq.symm]; simp only [mul_assoc]
      _ = _ := by rw [show a * c * d = d * a * c by ac_rfl]

end Langlands.KazhdanPatterson
