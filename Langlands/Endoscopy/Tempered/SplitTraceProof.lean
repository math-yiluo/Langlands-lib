import Langlands.Endoscopy.Tempered.SplitTraceStatement

noncomputable section

namespace Langlands.Endoscopy.SplitBC
open scoped _root_.Matrix
open Tempered TraceCartan

namespace Trace
variable {b : Family} {n : ℕ} {F : Type} [Field F]

private def sign (F : Type) [Field F] (i : Index b n) : F :=
  if b = .sp ∧ n ≤ i.val then -1 else 1

private theorem sign_sq (i : Index b n) : sign F i * sign F i = 1 := by
  unfold sign; split <;> simp

private theorem sign_rev (i : Index b n) :
    sign F i.rev = (if b = .sp then -1 else 1) * sign F i := by
  cases b
  · by_cases hi : n ≤ i.val
    · have hbound : i.val < 2 * n := i.isLt
      have : ¬ n ≤ i.rev.val := by rw [Fin.val_rev]; change ¬ n ≤ 2 * n - (i.val + 1); omega
      simp only [sign, true_and, hi, this, and_self, ite_true, ite_false]; simp
    · have : n ≤ i.rev.val := by rw [Fin.val_rev]; change n ≤ 2 * n - (i.val + 1); omega
      simp only [sign, true_and, hi, this, and_self, ite_true, ite_false]; simp
  · simp [sign]

private def adj (X : Mat b n F) : Mat b n F :=
  Matrix.of fun i j => sign F i * sign F j * X j.rev i.rev

private theorem mem (X : Mat b n F) : X ∈ lieSpace b n F ↔ ∀ i j, X i j + adj X i j = 0 := by
  have he (i j : Index b n) :
      (Xᵀ * gram b n F + gram b n F * X) j i.rev =
        X i j * sign F i + sign F j * X j.rev i.rev := by
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, gram, Matrix.of_apply,
      Fin.rev_injective.eq_iff, mul_ite, ite_mul, zero_mul, mul_zero]
    simp [sign]
  change Xᵀ * gram b n F + gram b n F * X = 0 ↔ _
  constructor
  · intro h i j
    have e := he i j
    rw [h, Matrix.zero_apply] at e
    simp only [adj, Matrix.of_apply]
    linear_combination -sign F i * e - X i j * sign_sq (F := F) i
  · intro h
    ext j k
    have e := h k.rev j
    have he' := he k.rev j
    rw [Fin.rev_rev] at he'
    rw [he', Matrix.zero_apply]
    simp only [adj, Matrix.of_apply, Fin.rev_rev] at e
    linear_combination sign F k.rev * e - sign F j * X j.rev k * sign_sq (F := F) k.rev

private theorem skew (X : Mat b n F) : X - adj X ∈ lieSpace b n F := by
  rw [mem]
  intro i j
  simp only [Matrix.sub_apply, adj, Matrix.of_apply, Fin.rev_rev, sign_rev]
  have hd : (if b = .sp then (-1 : F) else 1) ^ 2 = 1 := by split <;> norm_num
  have hi : sign F i ^ 2 = 1 := by rw [sq, sign_sq]
  have hj : sign F j ^ 2 = 1 := by rw [sq, sign_sq]
  ring_nf
  simp [hd, hi, hj]

private theorem adj_single (i j : Index b n) :
    adj (Matrix.single j i (1 : F)) =
      Matrix.single i.rev j.rev (sign F i * sign F j) := by
  ext a d
  simp only [adj, Matrix.of_apply, Matrix.single_apply]
  by_cases ha : a = i.rev
  · subst a
    by_cases hd : d = j.rev
    · subst d
      rw [Fin.rev_rev, Fin.rev_rev, sign_rev, sign_rev]
      by_cases h : b = .sp <;> simp [h]
    · have h : j ≠ d.rev := fun hh => hd (by rw [hh, Fin.rev_rev])
      simp [Ne.symm hd, h]
  · have h : i ≠ a.rev := fun hh => ha (by rw [hh, Fin.rev_rev])
    simp [Ne.symm ha, h]

private theorem sep [CharZero F] : (lieTrace b n F).SeparatingLeft := by
  intro X h
  apply Subtype.ext
  ext i j
  let A := Matrix.single j i (1 : F)
  have he : Matrix.trace (X.val * (A - adj A)) = 0 := h ⟨_, skew A⟩
  rw [Matrix.trace_mul_comm, Matrix.sub_mul, Matrix.trace_sub, adj_single,
    Matrix.trace_single_mul, Matrix.trace_single_mul, one_smul, smul_eq_mul] at he
  have hx := (mem X.val).mp X.property i j
  simp only [adj, Matrix.of_apply] at hx
  change X.val i j = 0
  linear_combination (he + hx) / 2

private def left (x : Fin n → F) (i : Index b n) : F :=
  if h : i.val < n then x ⟨i.val, h⟩ else 0

private def diag (x : Fin n → F) (i : Index b n) := left x i - left x i.rev

private theorem diag_row (x : Fin n → F) (i : Fin n) : diag x (row b i) = x i := by
  have h : ¬ (row b i).rev.val < n := by
    rw [Fin.val_rev]; cases b <;> simp only [size, row] <;> omega
  simp only [diag, left, dite_eq_right h, sub_zero]
  exact dite_eq_left i.isLt

private theorem diag_lie (x : Fin n → F) : Matrix.diagonal (diag x) ∈ lieSpace b n F := by
  rw [mem]
  intro i j
  by_cases h : i = j
  · subst j; simp [adj, sign_sq, diag]
  · simp [adj, h, Fin.rev_injective.ne (Ne.symm h)]

private theorem left_sum (x y : Fin n → F) :
    (∑ i : Index b n, left x i * left y i) = ∑ i, x i * y i := by
  let s := Finset.univ.filter (fun i : Index b n => i.val < n)
  rw [← Finset.sum_subset (Finset.subset_univ s) (by
    intro i _ hi
    simp [s] at hi
    simp only [left, dite_eq_right (not_lt.mpr hi), zero_mul])]
  symm
  refine Finset.sum_bij (fun i _ => row b i) ?_ ?_ ?_ ?_
  · intro i _; simp [s, row]
  · intro i _ j _ h; exact Fin.ext (congrArg (fun x : Index b n => x.val) h)
  · intro i hi
    simp [s] at hi
    exact ⟨⟨i.val, hi⟩, Finset.mem_univ _, rfl⟩
  · intro i _; simp [left, row]

private theorem diag_trace (x y : Fin n → F) :
    Matrix.trace (Matrix.diagonal (diag (b := b) x) * Matrix.diagonal (diag y)) =
      2 * ∑ i, x i * y i := by
  have h (i : Index b n) : diag x i * diag y i =
      left x i * left y i + left x i.rev * left y i.rev := by
    by_cases hi : i.val < n
    · have hh : ¬ i.rev.val < n := by rw [Fin.val_rev]; cases b <;> simp only [size] <;> omega
      simp only [diag, left, dite_eq_right hh, sub_zero, zero_mul, add_zero]
    · simp only [diag, left, dite_eq_right hi, zero_sub, zero_mul, zero_add, neg_mul_neg]
  rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  simp_rw [h]
  rw [Finset.sum_add_distrib, left_sum]
  have he := Equiv.sum_comp (Fin.revPerm (n := size b n))
    (fun i => left (b := b) x i * left y i)
  change (∑ i, x i * y i) + (∑ i : Index b n, left x (Fin.revPerm i) * left y (Fin.revPerm i)) = _
  rw [he, left_sum, two_mul]

private def strict (r : Index b n → Index b n → Prop) (F : Type) [Field F] :
    Submodule F (lieSpace b n F) where
  carrier := {X | ∀ i j, ¬ r i j → X.val i j = 0}
  zero_mem' := by intro i j _; rfl
  add_mem' {X Y} hx hy := by
    intro i j h
    change X.val i j + Y.val i j = 0
    rw [hx i j h, hy i j h, add_zero]
  smul_mem' c X hx := by
    intro i j h
    change c • X.val i j = 0
    rw [hx i j h, smul_zero]

private def project (r : Index b n → Index b n → Prop) [DecidableRel r]
    (hr : ∀ i j, r j.rev i.rev ↔ r i j) (X : lieSpace b n F) : strict r F :=
  ⟨⟨Matrix.of fun i j => if r i j then X.val i j else 0, by
    rw [mem]
    intro i j
    have h := (mem X.val).mp X.property i j
    by_cases hij : r i j <;> simp [adj, hr, hij] at h ⊢
    exact h⟩, by
    intro i j h
    exact ite_eq_right h⟩

private abbrev U (b : Family) (n : ℕ) (F : Type) [Field F] :=
  strict (b := b) (n := n) (· < ·) F
private abbrev W (b : Family) (n : ℕ) (F : Type) [Field F] :=
  strict (b := b) (n := n) (· > ·) F
private abbrev T (n : ℕ) (F : Type) [Field F] := Blocks (1 : Fˣ) n 0 0 0

private theorem add_diag (x y : Fin n → F) (i : Index b n) :
    diag (x + y) i = diag x i + diag y i := by
  simp only [diag, left]; split_ifs <;> simp <;> ring

private theorem smul_diag (c : F) (x : Fin n → F) (i : Index b n) :
    diag (c • x) i = c * diag x i := by
  simp only [diag, left]; split_ifs <;> simp; ring

private def assemble (b : Family) (n : ℕ) (F : Type) [Field F] :
    (T n F × U b n F × W b n F) →ₗ[F] lieSpace b n F where
  toFun x := (⟨Matrix.diagonal (diag x.1.1), diag_lie x.1.1⟩ : lieSpace b n F) +
    x.2.1.val + x.2.2.val
  map_add' x y := by
    apply Subtype.ext
    ext i j
    simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, Matrix.add_apply, Matrix.diagonal_apply,
      add_diag]
    split <;> ring
  map_smul' c x := by
    apply Subtype.ext
    ext i j
    simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul_of_tower, Submodule.coe_add,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply, smul_diag,
      RingHom.id_apply]
    split <;> ring

private theorem at_entry (x : T n F × U b n F × W b n F) (i j : Index b n) :
    (assemble b n F x).val i j = (if i = j then diag x.1.1 i else 0) +
      x.2.1.val.val i j + x.2.2.val.val i j := by
  rw [← Matrix.diagonal_apply]; rfl

private theorem inject (b : Family) (n : ℕ) (F : Type) [Field F] :
    Function.Injective (assemble b n F) := by
  suffices hz : ∀ x, assemble b n F x = 0 → x = 0 by
    intro x y h
    apply sub_eq_zero.mp
    exact hz (x - y) ((map_sub (assemble b n F) x y).trans (sub_eq_zero.mpr h))
  intro x hx
  have h (i j : Index b n) := at_entry x i j
  simp only [hx, Submodule.coe_zero, Matrix.zero_apply] at h
  refine Prod.ext (Prod.ext ?_ (Subsingleton.elim _ _)) (Prod.ext ?_ ?_)
  · funext i
    have he := h (row b i) (row b i)
    rw [ite_eq_left (rfl : row b i = row b i), diag_row, x.2.1.property _ _ (lt_irrefl _),
      x.2.2.property _ _ (lt_irrefl _), add_zero, add_zero] at he
    exact he.symm
  · apply Subtype.ext; apply Subtype.ext; ext i j
    by_cases hij : i < j
    · have he := h i j
      rw [ite_eq_right hij.ne, x.2.2.property _ _ hij.not_gt, zero_add, add_zero] at he
      exact he.symm
    · exact x.2.1.property i j hij
  · apply Subtype.ext; apply Subtype.ext; ext i j
    by_cases hij : j < i
    · have he := h i j
      rw [ite_eq_right hij.ne', x.2.1.property _ _ hij.not_gt, zero_add, zero_add] at he
      exact he.symm
    · exact x.2.2.property i j hij

variable [CharZero F]

private theorem read_diag (X : lieSpace b n F) (i : Index b n) :
    diag (fun k => X.val (row b k) (row b k)) i = X.val i i := by
  have he := (mem X.val).mp X.property i i
  simp only [adj, Matrix.of_apply, sign_sq, one_mul] at he
  by_cases h : i.val < n
  · have hr : ¬ i.rev.val < n := by rw [Fin.val_rev]; cases b <;> simp only [size] <;> omega
    simp only [diag, left, dite_eq_left h, dite_eq_right hr, sub_zero]; rfl
  · by_cases hr : i.rev.val < n
    · simp only [diag, left, dite_eq_right h, dite_eq_left hr, zero_sub]
      exact (eq_neg_of_add_eq_zero_left he).symm
    · have hi : i.rev = i := by
        apply Fin.ext
        rw [Fin.val_rev] at hr ⊢
        have hbound := i.isLt
        cases b <;> simp only [size] at hr hbound ⊢ <;> omega
      rw [hi] at he
      simp only [diag, hi, sub_self]
      linear_combination -he / 2

private theorem surject : Function.Surjective (assemble b n F) := by
  intro X
  let t : T n F := ⟨fun k => X.val (row b k) (row b k), 0⟩
  let u : U b n F := project (· < ·) (fun _ _ => Fin.rev_lt_rev) X
  let w : W b n F := project (· > ·) (fun _ _ => Fin.rev_lt_rev) X
  refine ⟨(t,u,w), ?_⟩
  apply Subtype.ext
  ext i j
  rw [at_entry]
  change (if i = j then diag (fun k => X.val (row b k) (row b k)) i else 0) +
    (if i < j then X.val i j else 0) + (if i > j then X.val i j else 0) = X.val i j
  rw [read_diag]
  rcases lt_trichotomy i j with h|h|h
  · simp [h, h.ne, h.not_gt]
  · subst j; simp
  · simp [h, h.ne', h.not_gt]

private def coords (b : Family) (n : ℕ) (F : Type) [Field F] [CharZero F] :
    (T n F × U b n F × W b n F) ≃ₗ[F] lieSpace b n F :=
  LinearEquiv.ofBijective (assemble b n F) ⟨inject b n F, surject⟩

private theorem coords_val (x : T n F) (u : U b n F) (w : W b n F) :
    (coords b n F (x,u,w)).val = Matrix.diagonal (diag x.1) + u.val.val + w.val.val := rfl

omit [CharZero F] in
private theorem diag_zero : Matrix.diagonal (diag (b := b) (0 : Fin n → F)) = 0 := by
  ext i j; simp [Matrix.diagonal_apply, diag, left]

private theorem upper_pair (u : U b n F) (t : T n F) (y : U b n F) :
    lieTrace b n F (coords b n F (0,u,0)) (coords b n F (t,y,0)) = 0 := by
  change Matrix.trace ((coords b n F (0,u,0)).val * (coords b n F (t,y,0)).val) = 0
  rw [coords_val, coords_val, show (0 : T n F).1 = 0 from rfl, diag_zero]
  simp only [Submodule.coe_zero, zero_add, add_zero, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.add_apply, Matrix.diagonal_apply]
  refine Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero fun j _ => ?_)
  by_cases h : i < j
  · rw [y.property j i h.not_gt, ite_eq_right h.ne', zero_add, mul_zero]
  · rw [u.property i j h, zero_mul]

private theorem lower_pair (w : W b n F) (t : T n F) (r : W b n F) :
    lieTrace b n F (coords b n F (0,0,w)) (coords b n F (t,0,r)) = 0 := by
  change Matrix.trace ((coords b n F (0,0,w)).val * (coords b n F (t,0,r)).val) = 0
  rw [coords_val, coords_val, show (0 : T n F).1 = 0 from rfl, diag_zero]
  simp only [Submodule.coe_zero, zero_add, add_zero, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.add_apply, Matrix.diagonal_apply]
  refine Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero fun j _ => ?_)
  by_cases h : j < i
  · rw [r.property j i h.not_gt, ite_eq_right h.ne, zero_add, mul_zero]
  · rw [w.property i j h, zero_mul]

end Trace

open Trace

private theorem toral_pair {b : Family} {n : ℕ} {F : Type} [Field F] [CharZero F]
    (x y : T n F) : lieTrace b n F (coords b n F (x,0,0)) (coords b n F (y,0,0)) =
      pairing (1 : Fˣ) x y := by
  change Matrix.trace ((coords b n F (x,0,0)).val * (coords b n F (y,0,0)).val) = _
  rw [coords_val, coords_val]
  simp only [Submodule.coe_zero, add_zero, diag_trace]
  simp [pairing]

theorem splitTrace : SplitTraceStatement := by
  intro F _ _ b n
  refine Realizes.blocks (β := lieTrace b n F) (U := ↥(U b n F)) (W := ↥(W b n F))
    (1 : Fˣ) n 0 0 0 (coords b n F) ?_ ?_ ?_ ?_ ?_
  · exact ⟨fun x y => Matrix.trace_mul_comm x.val y.val⟩
  · exact sep
  · intro u t y; exact upper_pair u t y
  · intro w t r; exact lower_pair w t r
  · intro x y; exact toral_pair (b := b) x y

end Langlands.Endoscopy.SplitBC
