import Langlands.Endoscopy.Tempered.UnitaryTraceStatement
import Langlands.Endoscopy.Tempered.TraceCartanProof

noncomputable section
namespace Langlands.Endoscopy.UnitaryRegular
open Shimura.KottwitzDual Tempered Tempered.TraceCartan
open scoped _root_.Matrix

namespace Trace
variable {F : Type} [Field F] {a : Fˣ} {n : ℕ}

private theorem nontrivial [CharZero F] (a : Fˣ) : conjugation a ≠ 1 := by
  intro h
  have he := congrArg (fun c : Extension a ≃ₐ[F] Extension a => (c ⟨0,1⟩).im) h
  change -(1 : F) = 1 at he
  exact two_ne_zero (by linear_combination -he : (2 : F) = 0)

private def sign (a : Fˣ) (i : Fin n) : Extension a := (-1) ^ i.val

private theorem sign_sq (i : Fin n) : sign a i * sign a i = 1 := by
  rw [sign, ← mul_pow]; simp

private theorem rev_sign (i j : Fin n) : sign a i.rev * sign a j.rev = sign a i * sign a j := by
  have h (k : Fin n) : sign a k.rev * sign a k = (-1 : Extension a) ^ (n-1) := by
    rw [sign, sign, ← pow_add, Fin.val_rev, show n - (k.val + 1) + k.val = n - 1 by omega]
  calc
    _ = sign a i.rev * sign a j.rev * (sign a i * sign a i) * (sign a j * sign a j) := by
      rw [sign_sq, sign_sq, mul_one, mul_one]
    _ = (sign a i.rev * sign a i) * (sign a j.rev * sign a j) * (sign a i * sign a j) := by ring
    _ = _ := by rw [h, h, ← mul_pow]; simp

private theorem star_sign (i : Fin n) : star (sign a i) = sign a i := by simp [sign]

private abbrev Mat (a : Fˣ) (n : ℕ) := Matrix (Fin n) (Fin n) (Extension a)

variable [Fact (¬ IsSquare (a : F))]

private theorem mem (X : Mat a n) : X ∈ lieSpace a n ↔ ∀ i j,
    star (X i j) + sign a i * sign a j * X j.rev i.rev = 0 := by
  have he (i j : Fin n) :
      ((X.map (conjugation a))ᵀ * signedAntidiagonal n (Extension a) +
        signedAntidiagonal n (Extension a) * X) j i.rev =
        star (X i j) * sign a i + sign a j * X j.rev i.rev := by
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
      signedAntidiagonal, Fin.rev_injective.eq_iff, mul_ite, ite_mul, zero_mul, mul_zero]
    simp [sign, show ∀ z, conjugation a z = star z from fun _ => rfl]
  change (X.map (conjugation a))ᵀ * _ + _ * X = 0 ↔ _
  constructor
  · intro h i j
    have e := he i j
    rw [h, Matrix.zero_apply] at e
    linear_combination -sign a i * e - star (X i j) * sign_sq (a := a) i
  · intro h
    ext j k : 1
    have e := h k.rev j
    have he' := he k.rev j
    rw [Fin.rev_rev] at e he'
    rw [he', Matrix.zero_apply]
    linear_combination sign a k.rev * e - sign a j * X j.rev k * sign_sq (a := a) k.rev

/-- The adjoint for the signed antidiagonal unitary form. -/
private def adj (X : Mat a n) : Mat a n :=
  Matrix.of fun i j => sign a i * sign a j * star (X j.rev i.rev)

/-- The skew part belongs to the rational Lie algebra. -/
private theorem skew (X : Mat a n) : X - adj X ∈ lieSpace a n := by
  rw [mem]
  intro i j
  simp only [Matrix.sub_apply, adj, Matrix.of_apply, Fin.rev_rev, rev_sign,
    star_sub, star_mul, star_sign, star_star]
  have hs : sign a i * sign a j * (sign a i * sign a j) = 1 := by
    rw [mul_mul_mul_comm, sign_sq, sign_sq, one_mul]
  linear_combination -star (X i j) * hs

omit [Fact (¬ IsSquare (a : F))] in
private theorem adj_single (i j : Fin n) (z : Extension a) :
    adj (Matrix.single j i z) = Matrix.single i.rev j.rev (sign a i * sign a j * star z) := by
  ext k d : 1
  simp only [adj, Matrix.of_apply, Matrix.single_apply]
  by_cases hk : k = i.rev
  · subst k
    by_cases hd : d = j.rev
    · subst d
      simp [rev_sign]
    · have h : j ≠ d.rev := fun hh => hd (by rw [hh, Fin.rev_rev])
      simp [Ne.symm hd, h]
  · have h : i ≠ k.rev := fun hh => hk (by rw [hh, Fin.rev_rev])
    simp [Ne.symm hk, h]

private theorem sep [CharZero F] : (lieTrace a n).SeparatingLeft := by
  intro X h
  apply Subtype.ext
  ext i j : 1
  change X.val i j = 0
  by_contra hne
  let z := (X.val i j)⁻¹
  let A := Matrix.single j i z
  have he : Algebra.trace F (Extension a) (Matrix.trace (X.val * (A - adj A))) / 2 = 0 :=
    h ⟨_, skew A⟩
  have hx := (mem X.val).mp X.property i j
  have h1 : z * X.val i j = 1 := inv_mul_cancel₀ hne
  have h2 : sign a i * sign a j * star z * X.val j.rev i.rev = -1 := by
    rw [mul_right_comm, eq_neg_of_add_eq_zero_right hx, neg_mul, ← star_mul, h1, star_one]
  rw [Matrix.trace_mul_comm, Matrix.sub_mul, Matrix.trace_sub, adj_single,
    Matrix.trace_single_mul, Matrix.trace_single_mul, smul_eq_mul, smul_eq_mul, h1, h2,
    trace_apply] at he
  simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.re_neg, QuadraticAlgebra.re_one] at he
  norm_num at he

private abbrev Slots (n : ℕ) := Fin (n/2) ⊕ Fin (n/2) ⊕ Fin (n%2)

private def row (i : Fin (n/2)) : Fin n := ⟨i.val, by omega⟩
private def center (i : Fin (n%2)) : Fin n := ⟨n/2 + i.val, by omega⟩

private theorem center_rev (i : Fin (n%2)) : (center i).rev = center i := by
  apply Fin.ext
  simp only [Fin.val_rev, center]
  omega

private def slot (n : ℕ) : Slots n → Fin n :=
  Sum.elim row (Sum.elim (fun i => (row i).rev) center)

private def place (n : ℕ) : Slots n ≃ Fin n :=
  Equiv.ofBijective (slot n) (by
    constructor
    · intro i j h
      rcases i with i | i | i <;> rcases j with j | j | j <;>
        simp only [slot, Sum.elim_inl, Sum.elim_inr, Fin.ext_iff, Fin.val_rev,
          row, center, Sum.inl.injEq, Sum.inr.injEq] at h ⊢ <;> omega
    · intro i
      by_cases hl : i.val < n / 2
      · exact ⟨.inl ⟨i.val, hl⟩, rfl⟩
      by_cases hr : i.rev.val < n / 2
      · exact ⟨.inr (.inl ⟨i.rev.val, hr⟩), Fin.rev_rev i⟩
      rw [Fin.val_rev] at hr
      refine ⟨.inr (.inr ⟨0, by omega⟩), Fin.ext ?_⟩
      change n/2 + 0 = i.val
      omega)

private abbrev T (a : Fˣ) (n : ℕ) := Blocks a 0 (n/2) 0 (n%2)

private def diag (x : T a n) (i : Fin n) : Extension a :=
  Sum.elim x.2.1 (Sum.elim (fun k => -conjugation a (x.2.1 k))
    (fun k => (x.2.2.2 k).val)) ((place n).symm i)

omit [Fact (¬ IsSquare (a : F))] in
private theorem diag_row (x : T a n) (i : Fin (n/2)) : diag x (row i) = x.2.1 i := by
  change diag x (place n (.inl i)) = _
  rw [diag, Equiv.symm_apply_apply]; rfl

omit [Fact (¬ IsSquare (a : F))] in
private theorem diag_rev (x : T a n) (i : Fin (n/2)) :
    diag x (row i).rev = -star (x.2.1 i) := by
  change diag x (place n (.inr (.inl i))) = _
  rw [diag, Equiv.symm_apply_apply]; rfl

omit [Fact (¬ IsSquare (a : F))] in
private theorem diag_center (x : T a n) (i : Fin (n%2)) :
    diag x (center i) = (x.2.2.2 i).val := by
  change diag x (place n (.inr (.inr i))) = _
  rw [diag, Equiv.symm_apply_apply]; rfl

omit [Fact (¬ IsSquare (a : F))] in
private theorem star_zero (z : Extension a) :
    star z + z = 0 ↔ Algebra.trace F (Extension a) z = 0 := by
  rw [trace_apply]
  constructor
  · intro h
    simpa [two_mul] using congrArg QuadraticAlgebra.re h
  · intro h
    ext
    · simpa [two_mul] using h
    · simp

omit [Fact (¬ IsSquare (a : F))] in
private theorem diag_rel (x : T a n) (i : Fin n) : star (diag x i) + diag x i.rev = 0 := by
  obtain ⟨k,rfl⟩ := (place n).surjective i
  rcases k with k | k | k
  · change star (diag x (row k)) + diag x (row k).rev = 0
    rw [diag_row, diag_rev, add_neg_cancel]
  · change star (diag x (row k).rev) + diag x (row k).rev.rev = 0
    rw [diag_rev, Fin.rev_rev, diag_row, star_neg, star_star, neg_add_cancel]
  · change star (diag x (center k)) + diag x (center k).rev = 0
    rw [center_rev, diag_center, star_zero]
    exact (x.2.2.2 k).property

private theorem diag_lie (x : T a n) : Matrix.diagonal (diag x) ∈ lieSpace a n := by
  rw [mem]
  intro i j
  by_cases h : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, sign_sq, one_mul, diag_rel]
  · simp [h, Ne.symm h]

omit [Fact (¬ IsSquare (a : F))] in
private theorem add_diag (x y : T a n) (i : Fin n) : diag (x+y) i = diag x i + diag y i := by
  unfold diag
  rcases (place n).symm i with k | k | k <;> simp [add_comm]

omit [Fact (¬ IsSquare (a : F))] in
private theorem smul_diag (c : F) (x : T a n) (i : Fin n) : diag (c • x) i = c • diag x i := by
  unfold diag
  rcases (place n).symm i with k | k | k <;> simp

omit [Fact (¬ IsSquare (a : F))] in
private theorem diag_trace [CharZero F] (x y : T a n) :
    Algebra.trace F (Extension a) (Matrix.trace (Matrix.diagonal (diag x) *
      Matrix.diagonal (diag y))) / 2 = pairing a x y := by
  have ht (u v : Extension a) : Algebra.trace F (Extension a) (star u * star v) =
      Algebra.trace F (Extension a) (u * v) := by
    rw [mul_comm (star u), ← star_mul, trace_apply, trace_apply]; simp
  rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal,
    ← Equiv.sum_comp (place n), Fintype.sum_sum_type, Fintype.sum_sum_type]
  change Algebra.trace F (Extension a) ((∑ i, diag x (row i) * diag y (row i)) +
    ((∑ i, diag x (row i).rev * diag y (row i).rev) +
      (∑ i, diag x (center i) * diag y (center i)))) / 2 = _
  simp only [map_add, map_sum, diag_row, diag_rev, diag_center, neg_mul_neg, ht, pairing,
    Finset.univ_eq_empty, Finset.sum_empty, mul_zero, zero_add, add_zero]
  ring

private def strict (r : Fin n → Fin n → Prop) (a : Fˣ) [Fact (¬ IsSquare (a : F))] :
    Submodule F (lieSpace a n) where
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

private def project (r : Fin n → Fin n → Prop) [DecidableRel r]
    (hr : ∀ i j, r j.rev i.rev ↔ r i j) (X : lieSpace a n) : strict r a :=
  ⟨⟨Matrix.of fun i j => if r i j then X.val i j else 0, by
    rw [mem]
    intro i j
    have h := (mem X.val).mp X.property i j
    by_cases hij : r i j <;> simp [hr, hij] at h ⊢
    exact h⟩, by
    intro i j h
    exact ite_eq_right h⟩

private abbrev U (a : Fˣ) [Fact (¬ IsSquare (a : F))] (n : ℕ) :=
  strict (n := n) (· < ·) a
private abbrev W (a : Fˣ) [Fact (¬ IsSquare (a : F))] (n : ℕ) :=
  strict (n := n) (· > ·) a

private def assemble (a : Fˣ) [Fact (¬ IsSquare (a : F))] (n : ℕ) :
    (T a n × U a n × W a n) →ₗ[F] lieSpace a n where
  toFun x := (⟨Matrix.diagonal (diag x.1), diag_lie x.1⟩ : lieSpace a n) +
    x.2.1.val + x.2.2.val
  map_add' x y := by
    apply Subtype.ext
    ext i j : 1
    simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, Matrix.add_apply, Matrix.diagonal_apply,
      add_diag]
    split <;> ring
  map_smul' c x := by
    apply Subtype.ext
    ext i j : 1
    simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul_of_tower, Submodule.coe_add,
      Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_diag,
      RingHom.id_apply]
    simp only [smul_add]
    split <;> simp

private theorem at_entry (x : T a n × U a n × W a n) (i j : Fin n) :
    (assemble a n x).val i j = (if i = j then diag x.1 i else 0) +
      x.2.1.val.val i j + x.2.2.val.val i j := by
  rw [← Matrix.diagonal_apply]; rfl

private theorem inject (a : Fˣ) [Fact (¬ IsSquare (a : F))] (n : ℕ) :
    Function.Injective (assemble a n) := by
  suffices hz : ∀ x, assemble a n x = 0 → x = 0 by
    intro x y h
    apply sub_eq_zero.mp
    exact hz (x - y) ((map_sub (assemble a n) x y).trans (sub_eq_zero.mpr h))
  intro x hx
  have h (i j : Fin n) := at_entry x i j
  simp only [hx, Submodule.coe_zero, Matrix.zero_apply] at h
  have hd (i : Fin n) : diag x.1 i = 0 := by
    have he := h i i
    rw [ite_eq_left (rfl : i = i), x.2.1.property _ _ (lt_irrefl _),
      x.2.2.property _ _ (lt_irrefl _), add_zero, add_zero] at he
    exact he.symm
  refine Prod.ext (Prod.ext (Subsingleton.elim _ _) (Prod.ext ?_ (Prod.ext
    (Subsingleton.elim _ _) ?_))) (Prod.ext ?_ ?_)
  · funext i
    exact (diag_row x.1 i).symm.trans (hd (row i))
  · funext i
    apply Subtype.ext
    exact (diag_center x.1 i).symm.trans (hd (center i))
  · apply Subtype.ext; apply Subtype.ext; ext i j : 1
    by_cases hij : i < j
    · have he := h i j
      rw [ite_eq_right hij.ne, x.2.2.property _ _ hij.not_gt, zero_add, add_zero] at he
      exact he.symm
    · exact x.2.1.property i j hij
  · apply Subtype.ext; apply Subtype.ext; ext i j : 1
    by_cases hij : j < i
    · have he := h i j
      rw [ite_eq_right hij.ne', x.2.1.property _ _ hij.not_gt, zero_add, zero_add] at he
      exact he.symm
    · exact x.2.2.property i j hij

private theorem reflect (X : lieSpace a n) (i : Fin n) :
    -star (X.val i i) = X.val i.rev i.rev := by
  have h := (mem X.val).mp X.property i i
  rw [sign_sq, one_mul] at h
  exact (eq_neg_of_add_eq_zero_right h).symm

private def read (X : lieSpace a n) : T a n :=
  ⟨0, fun i => X.val (row i) (row i), 0, fun i => ⟨X.val (center i) (center i), by
    apply LinearMap.mem_ker.mpr
    rw [← star_zero]
    have h := reflect X (center i)
    rw [center_rev] at h
    exact add_eq_zero_iff_eq_neg.mpr (neg_eq_iff_eq_neg.mp h)⟩⟩

private theorem read_diag (X : lieSpace a n) (i : Fin n) : diag (read X) i = X.val i i := by
  obtain ⟨k,rfl⟩ := (place n).surjective i
  rcases k with k | k | k
  · exact diag_row (read X) k
  · exact (diag_rev (read X) k).trans (reflect X (row k))
  · exact diag_center (read X) k

private theorem surject : Function.Surjective (assemble a n) := by
  intro X
  let t : T a n := read X
  let u : U a n := project (· < ·) (fun _ _ => Fin.rev_lt_rev) X
  let w : W a n := project (· > ·) (fun _ _ => Fin.rev_lt_rev) X
  refine ⟨(t,u,w), ?_⟩
  apply Subtype.ext
  ext i j : 1
  rw [at_entry]
  change (if i = j then diag (read X) i else 0) +
    (if i < j then X.val i j else 0) + (if i > j then X.val i j else 0) = X.val i j
  rw [read_diag]
  rcases lt_trichotomy i j with h|h|h
  · simp [h, h.ne, h.not_gt]
  · subst j; simp
  · simp [h, h.ne', h.not_gt]

private def coords (a : Fˣ) [Fact (¬ IsSquare (a : F))] (n : ℕ) :
    (T a n × U a n × W a n) ≃ₗ[F] lieSpace a n :=
  LinearEquiv.ofBijective (assemble a n) ⟨inject a n, surject⟩

private theorem coords_val (x : T a n) (u : U a n) (w : W a n) :
    (coords a n (x,u,w)).val = Matrix.diagonal (diag x) + u.val.val + w.val.val := rfl

omit [Fact (¬ IsSquare (a : F))] in
private theorem diag_zero : Matrix.diagonal (diag (0 : T a n)) = 0 := by
  have he (i : Fin n) : diag (0 : T a n) i = 0 := by
    unfold diag
    rcases (place n).symm i with k | k | k <;> simp
  ext i j : 1
  simp [Matrix.diagonal_apply, he]

private theorem upper_pair (u : U a n) (t : T a n) (y : U a n) :
    lieTrace a n (coords a n (0,u,0)) (coords a n (t,y,0)) = 0 := by
  change Algebra.trace F (Extension a) (Matrix.trace ((coords a n (0,u,0)).val * (coords a n (t,y,0)).val)) / 2 = 0
  rw [coords_val, coords_val, diag_zero]
  refine (congrArg (fun z => Algebra.trace F (Extension a) z / 2) ?_).trans
    (show Algebra.trace F (Extension a) 0 / 2 = 0 by simp)
  simp only [Submodule.coe_zero, zero_add, add_zero, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.add_apply, Matrix.diagonal_apply]
  refine Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero fun j _ => ?_)
  by_cases h : i < j
  · rw [y.property j i h.not_gt, ite_eq_right h.ne', zero_add, mul_zero]
  · rw [u.property i j h, zero_mul]

private theorem lower_pair (w : W a n) (t : T a n) (r : W a n) :
    lieTrace a n (coords a n (0,0,w)) (coords a n (t,0,r)) = 0 := by
  change Algebra.trace F (Extension a) (Matrix.trace ((coords a n (0,0,w)).val * (coords a n (t,0,r)).val)) / 2 = 0
  rw [coords_val, coords_val, diag_zero]
  refine (congrArg (fun z => Algebra.trace F (Extension a) z / 2) ?_).trans
    (show Algebra.trace F (Extension a) 0 / 2 = 0 by simp)
  simp only [Submodule.coe_zero, zero_add, add_zero, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.add_apply, Matrix.diagonal_apply]
  refine Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero fun j _ => ?_)
  by_cases h : j < i
  · rw [r.property j i h.not_gt, ite_eq_right h.ne, zero_add, mul_zero]
  · rw [w.property i j h, zero_mul]

private theorem toral_pair [CharZero F] (x y : T a n) :
    lieTrace a n (coords a n (x,0,0)) (coords a n (y,0,0)) = pairing a x y := by
  change Algebra.trace F (Extension a) (Matrix.trace ((coords a n (x,0,0)).val *
    (coords a n (y,0,0)).val)) / 2 = _
  rw [coords_val, coords_val]
  simp only [Submodule.coe_zero, add_zero, diag_trace]

end Trace

open Trace

theorem unitaryTrace : UnitaryTraceStatement := by
  intro F _ _ a _ n
  refine ⟨Trace.nontrivial a, ?_⟩
  have h := Realizes.blocks (β := lieTrace a n) (U := ↥(U a n)) (W := ↥(W a n))
    a 0 (n/2) 0 (n%2) (coords a n)
  rw [zero_add, add_zero] at h
  apply h
  · constructor
    intro x y
    change Algebra.trace F (Extension a) (Matrix.trace (x.val * y.val)) / 2 = _
    rw [Matrix.trace_mul_comm]; rfl
  · exact sep
  · intro u t y; exact upper_pair u t y
  · intro w t r; exact lower_pair w t r
  · intro x y; exact toral_pair x y

end Langlands.Endoscopy.UnitaryRegular
