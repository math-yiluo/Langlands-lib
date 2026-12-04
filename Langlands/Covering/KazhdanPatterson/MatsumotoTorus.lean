import Langlands.KTheory.MilnorK2Laws
import Langlands.Covering.KazhdanPatterson.MatsumotoSigns
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Matsumoto's extension of the diagonal torus

Fix a Steinberg symbol `c` on a field `F` with values in a commutative group `A`; write
`sy c a b` for `c a b` viewed in the additive group `Additive A`. On the set
`(Fin n → Fˣ) × A` of pairs of a diagonal matrix and an element of `A` the product

`(d, a) (e, b) = (d e, a + b + β(d, e))`,  `β(d, e) = ∑_{l < k} c(d_k, e_l)`

is a group law (`β` is biadditive), a central extension `TorusExt c n` of the diagonal torus of
`GL_n(F)` by `A`. It is a variant of the group `H` of Milnor, *Introduction to Algebraic
K-Theory*, §12 (printed p. 109), here over the whole diagonal torus of the general linear group:
Milnor's cocycle is `∑_{i ≥ j} c(u_i, v_j)`, with the weak inequality, while `β` uses the strict
one. Consequently the commutator pairing `κ(d, e) = β(d, e) - β(e, d)` is, on diagonals with
`∏ e_i = 1`, equal to `-∑_i c(d_i, e_i)` (`kappa_eq_neg_sum`), the inverse of the value
`∏_i c(u_i, v_i)` of Milnor's Lemma 12.1.

To each permutation `σ` is attached the automorphism `torusAct c σ` of `TorusExt c n`, which
permutes the diagonal entries and corrects the `A`-coordinate by the inversions of `σ` and by the
signs of the signed permutation matrix `N_σ`; it lifts conjugation by `N_σ` (compare Milnor,
Lemma 12.3, where the automorphisms are attached to monomial matrices). These automorphisms do
not form an action of the permutation group: by `torusAct_simpleSwap_comp`, composing the
automorphism of a simple reflection `s_i` with that of `σ` gives the automorphism of `s_i σ` only
up to conjugation by the lift `htil c i` of the diagonal sign matrix `N_{s_i}²`.
-/

noncomputable section

namespace Langlands.KazhdanPatterson.Matsumoto

open KTheory Finset Equiv
open scoped commutatorElement

universe u v

variable {F : Type u} [Field F] {A : Type v} [CommGroup A]

section Symbol

variable (c : SteinbergSymbol F A)

/-- The symbol in additive notation. -/
def sy (a b : Fˣ) : Additive A := Additive.ofMul (c a b)

variable {c}

@[simp] theorem sy_mul_left (a b x : Fˣ) : sy c (a * b) x = sy c a x + sy c b x := by
  simp only [sy, c.map_mul_left, ofMul_mul]

@[simp] theorem sy_mul_right (x a b : Fˣ) : sy c x (a * b) = sy c x a + sy c x b := by
  simp only [sy, c.map_mul_right, ofMul_mul]

@[simp] theorem sy_one_left (x : Fˣ) : sy c 1 x = 0 := by
  have h := sy_mul_left (c := c) 1 1 x
  rw [one_mul] at h
  exact left_eq_add.mp h

@[simp] theorem sy_one_right (x : Fˣ) : sy c x 1 = 0 := by
  have h := sy_mul_right (c := c) x 1 1
  rw [one_mul] at h
  exact left_eq_add.mp h

@[simp] theorem sy_inv_left (a x : Fˣ) : sy c a⁻¹ x = -sy c a x := by
  apply eq_neg_of_add_eq_zero_left
  rw [← sy_mul_left, inv_mul_cancel, sy_one_left]

@[simp] theorem sy_inv_right (x a : Fˣ) : sy c x a⁻¹ = -sy c x a := by
  apply eq_neg_of_add_eq_zero_left
  rw [← sy_mul_right, inv_mul_cancel, sy_one_right]

theorem sy_neg_self (a : Fˣ) : sy c a (-a) = 0 := by
  simp only [sy, c.neg_self, ofMul_one]

theorem sy_swap (a b : Fˣ) : sy c b a = -sy c a b := by
  apply eq_neg_of_add_eq_zero_left
  simp only [sy, ← ofMul_mul, mul_comm (c b a), c.mul_swap, ofMul_one]

theorem sy_steinberg (a b : Fˣ) (h : (a : F) + (b : F) = 1) : sy c a b = 0 := by
  simp only [sy, c.steinberg a b h, ofMul_one]

theorem sy_self (a : Fˣ) : sy c a a = sy c a (-1) := by
  have h : a = -1 * -a := by rw [neg_one_mul, neg_neg]
  conv_lhs => rw [show sy c a a = sy c a (-1 * -a) by rw [← h]]
  rw [sy_mul_right, sy_neg_self, add_zero]

theorem sy_negOne_add_self (x : Fˣ) : sy c (-1) x + sy c (-1) x = 0 := by
  rw [← sy_mul_left, neg_one_mul, neg_neg, sy_one_left]

theorem sy_negOne_right_add_self (x : Fˣ) : sy c x (-1) + sy c x (-1) = 0 := by
  rw [← sy_mul_right, neg_one_mul, neg_neg, sy_one_right]

theorem sy_neg_negOne (x : Fˣ) : -sy c (-1) x = sy c (-1) x :=
  neg_eq_of_add_eq_zero_left (sy_negOne_add_self x)

theorem sy_self' (a : Fˣ) : sy c a a = sy c (-1) a := by
  rw [sy_self, sy_swap, sy_neg_negOne]

theorem sy_sum_right (x : Fˣ) {ι : Type*} (s : Finset ι) (f : ι → Fˣ) :
    sy c x (∏ i ∈ s, f i) = ∑ i ∈ s, sy c x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [prod_insert hi, sum_insert hi, sy_mul_right, ih]

theorem sy_sum_left (x : Fˣ) {ι : Type*} (s : Finset ι) (f : ι → Fˣ) :
    sy c (∏ i ∈ s, f i) x = ∑ i ∈ s, sy c (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [prod_insert hi, sum_insert hi, sy_mul_left, ih]

end Symbol

/-! ### The biadditive cocycle -/

section Cocycle

variable (c : SteinbergSymbol F A) {n : ℕ}

/-- The cocycle `β(d, e) = ∑_{l < k} c(d_k, e_l)`, the strict-index variant of Milnor's cocycle
`∑_{i ≥ j} c(u_i, v_j)`. -/
def beta (d e : Fin n → Fˣ) : Additive A :=
  ∑ p : Fin n × Fin n, if p.2 < p.1 then sy c (d p.1) (e p.2) else 0

variable {c}

theorem beta_mul_left (d d' e : Fin n → Fˣ) :
    beta c (d * d') e = beta c d e + beta c d' e := by
  simp only [beta, ← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  split_ifs <;> simp

theorem beta_mul_right (d e e' : Fin n → Fˣ) :
    beta c d (e * e') = beta c d e + beta c d e' := by
  simp only [beta, ← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  split_ifs <;> simp

@[simp] theorem beta_one_left (e : Fin n → Fˣ) : beta c 1 e = 0 := by
  simp [beta]

@[simp] theorem beta_one_right (d : Fin n → Fˣ) : beta c d 1 = 0 := by
  simp [beta]

theorem beta_inv_left (d e : Fin n → Fˣ) : beta c d⁻¹ e = -beta c d e := by
  apply eq_neg_of_add_eq_zero_left
  rw [← beta_mul_left, inv_mul_cancel, beta_one_left]

theorem beta_inv_right (d e : Fin n → Fˣ) : beta c d e⁻¹ = -beta c d e := by
  apply eq_neg_of_add_eq_zero_left
  rw [← beta_mul_right, inv_mul_cancel, beta_one_right]

variable (c)

/-- The commutator pairing `κ(d, e) = β(d, e) - β(e, d)`. -/
def kappa (d e : Fin n → Fˣ) : Additive A := beta c d e - beta c e d

variable {c}

/-- On diagonals with `∏ e_i = 1` the commutator pairing is `κ(d, e) = -∑_i c(d_i, e_i)`: by skew
symmetry `κ(d, e)` is the sum of `c(d_k, e_l)` over all `k ≠ l`, and the sum over all pairs
vanishes. With Milnor's cocycle `∑_{i ≥ j} c(u_i, v_j)` the same computation gives
`+∑_i c(u_i, v_i)` (his Lemma 12.1). -/
theorem kappa_eq_neg_sum (d e : Fin n → Fˣ) (he : ∏ i, e i = 1) :
    kappa c d e = -∑ i, sy c (d i) (e i) := by
  have hall : ∑ p : Fin n × Fin n, sy c (d p.1) (e p.2) = 0 := by
    rw [Fintype.sum_prod_type]
    simp only [← sy_sum_right, he, sy_one_right, sum_const_zero]
  have hswap : beta c e d =
      -∑ p : Fin n × Fin n, if p.1 < p.2 then sy c (d p.1) (e p.2) else 0 := by
    rw [beta, ← sum_neg_distrib]
    refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun p => ?_
    simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
    by_cases hp : p.2 < p.1
    · simp only [hp, ite_true]
      exact sy_swap (c := c) _ _
    · simp only [hp, ite_false, neg_zero]
  have hdiag : ∑ i, sy c (d i) (e i) =
      ∑ p : Fin n × Fin n, if p.1 = p.2 then sy c (d p.1) (e p.2) else 0 := by
    simp [Fintype.sum_prod_type]
  have hsplit : ∑ p : Fin n × Fin n, sy c (d p.1) (e p.2) =
      (∑ p : Fin n × Fin n, if p.2 < p.1 then sy c (d p.1) (e p.2) else 0) +
      (∑ p : Fin n × Fin n, if p.1 < p.2 then sy c (d p.1) (e p.2) else 0) +
      ∑ i, sy c (d i) (e i) := by
    rw [hdiag, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · simp [h, h.ne, lt_asymm h]
    · simp [h]
    · simp [h, h.ne', lt_asymm h]
  rw [hall] at hsplit
  rw [kappa, hswap, sub_neg_eq_add, beta]
  exact eq_neg_of_add_eq_zero_left hsplit.symm

end Cocycle

/-! ### The extension group -/

/-- The central extension of the diagonal torus of `GL_n(F)` by `A` defined by the cocycle `beta`
(a variant of Milnor's group `H`). -/
@[ext]
structure TorusExt (c : SteinbergSymbol F A) (n : ℕ) where
  /-- The diagonal entries. -/
  d : Fin n → Fˣ
  /-- The coordinate in `A`, written additively. -/
  a : Additive A

namespace TorusExt

variable {c : SteinbergSymbol F A} {n : ℕ}

instance : Mul (TorusExt c n) := ⟨fun x y => ⟨x.d * y.d, x.a + y.a + beta c x.d y.d⟩⟩
instance : One (TorusExt c n) := ⟨⟨1, 0⟩⟩
instance : Inv (TorusExt c n) := ⟨fun x => ⟨x.d⁻¹, -x.a - beta c x.d x.d⁻¹⟩⟩

@[simp] theorem mul_d (x y : TorusExt c n) : (x * y).d = x.d * y.d := rfl
@[simp] theorem mul_a (x y : TorusExt c n) : (x * y).a = x.a + y.a + beta c x.d y.d := rfl
@[simp] theorem one_d : (1 : TorusExt c n).d = 1 := rfl
@[simp] theorem one_a : (1 : TorusExt c n).a = 0 := rfl
@[simp] theorem inv_d (x : TorusExt c n) : x⁻¹.d = x.d⁻¹ := rfl
@[simp] theorem inv_a (x : TorusExt c n) : x⁻¹.a = -x.a - beta c x.d x.d⁻¹ := rfl

instance : Group (TorusExt c n) where
  mul_assoc x y z := by
    ext1
    · simp [mul_assoc]
    · simp only [mul_a, mul_d, beta_mul_left, beta_mul_right]; abel
  one_mul x := by ext1 <;> simp
  mul_one x := by ext1 <;> simp
  inv_mul_cancel x := by
    ext1
    · simp
    · simp only [mul_a, inv_a, inv_d, one_a, beta_inv_left, beta_inv_right]; abel

/-- The central copy of `A`. -/
def ofA (a : Additive A) : TorusExt c n := ⟨1, a⟩

@[simp] theorem ofA_d (a : Additive A) : (ofA a : TorusExt c n).d = 1 := rfl
@[simp] theorem ofA_a (a : Additive A) : (ofA a : TorusExt c n).a = a := rfl

theorem ofA_add (a b : Additive A) : (ofA (a + b) : TorusExt c n) = ofA a * ofA b := by
  ext1 <;> simp

@[simp] theorem ofA_zero : (ofA 0 : TorusExt c n) = 1 := rfl

theorem ofA_inv (a : Additive A) : (ofA a : TorusExt c n)⁻¹ = ofA (-a) := by
  apply inv_eq_of_mul_eq_one_right
  rw [← ofA_add, add_neg_cancel, ofA_zero]

theorem ofA_comm (a : Additive A) (x : TorusExt c n) : ofA a * x = x * ofA a := by
  ext1
  · simp [mul_comm]
  · simp only [mul_a, ofA_a, ofA_d, beta_one_left, beta_one_right]; abel

theorem ofA_mem_center (a : Additive A) : (ofA a : TorusExt c n) ∈ Subgroup.center _ :=
  Subgroup.mem_center_iff.mpr fun x => (ofA_comm a x).symm

theorem mul_ofA_a (x : TorusExt c n) (a : Additive A) : (x * ofA a).a = x.a + a := by
  simp

theorem mul_ofA_d (x : TorusExt c n) (a : Additive A) : (x * ofA a).d = x.d := by
  simp

/-- An element is determined by its diagonal part up to the central `A`. -/
theorem eq_mul_ofA_of_d_eq {x y : TorusExt c n} (h : x.d = y.d) : x = y * ofA (x.a - y.a) := by
  ext1
  · simp [h]
  · simp

/-- The twisted commutativity `x y = y x · κ(x, y)`. -/
theorem mul_comm' (x y : TorusExt c n) : x * y = y * x * ofA (kappa c x.d y.d) := by
  ext1
  · simp [mul_comm]
  · simp only [mul_a, mul_d, ofA_a, ofA_d, beta_one_right, kappa]; abel

/-- The commutator `x y x⁻¹ y⁻¹` is the central element `κ(x.d, y.d)`; see `kappa_eq_neg_sum` for
its value on diagonals of determinant one and the comparison with Milnor's Lemma 12.1. -/
theorem commutatorElement_eq (x y : TorusExt c n) : ⁅x, y⁆ = ofA (kappa c x.d y.d) := by
  rw [commutatorElement_def, mul_comm' x y]
  have := ofA_comm (c := c) (kappa c x.d y.d) (y * x)
  rw [← this]
  group

theorem conj_eq (x y : TorusExt c n) : x * y * x⁻¹ = y * ofA (kappa c x.d y.d) := by
  have h := commutatorElement_eq x y
  rw [commutatorElement_def] at h
  calc x * y * x⁻¹ = (x * y * x⁻¹ * y⁻¹) * y := by group
    _ = ofA (kappa c x.d y.d) * y := by rw [h]
    _ = _ := ofA_comm _ _

end TorusExt


/-! ### Automorphisms attached to signed permutation matrices -/

section Action

variable (c : SteinbergSymbol F A) {n : ℕ}

/-- The inversion correction `∑_{k < l, σ l < σ k} c(e_k, e_l)`. -/
def gamma0 (σ : Perm (Fin n)) (e : Fin n → Fˣ) : Additive A :=
  ∑ p : Fin n × Fin n, if p.1 < p.2 ∧ σ p.2 < σ p.1 then sy c (e p.1) (e p.2) else 0

/-- The sign correction `∑_k c(colSign σ k, e_k)`. -/
def signSum (σ : Perm (Fin n)) (e : Fin n → Fˣ) : Additive A :=
  ∑ k, sy c (colSign σ k) (e k)

/-- The mixed term in `gamma0 σ (d * e)`. -/
def cross (σ : Perm (Fin n)) (d e : Fin n → Fˣ) : Additive A :=
  ∑ p : Fin n × Fin n,
    if p.1 < p.2 ∧ σ p.2 < σ p.1 then sy c (d p.1) (e p.2) + sy c (e p.1) (d p.2) else 0

variable {c}

theorem gamma0_mul (σ : Perm (Fin n)) (d e : Fin n → Fˣ) :
    gamma0 c σ (d * e) = gamma0 c σ d + gamma0 c σ e + cross c σ d e := by
  simp only [gamma0, cross, ← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  split_ifs
  · simp only [Pi.mul_apply, sy_mul_left, sy_mul_right]; abel
  · simp

theorem signSum_mul (σ : Perm (Fin n)) (d e : Fin n → Fˣ) :
    signSum c σ (d * e) = signSum c σ d + signSum c σ e := by
  simp only [signSum, Pi.mul_apply, sy_mul_right, sum_add_distrib]

private theorem pointwise_perm (σ : Perm (Fin n)) (a b : Fin n) (X : Additive A) :
    (if σ b < σ a then X else 0) = (if b < a then X else 0) +
      ((if a < b ∧ σ b < σ a then X else 0) + (if b < a ∧ σ a < σ b then -X else 0)) := by
  rcases lt_trichotomy a b with h | rfl | h
  · simp [h, h.not_gt]
  · simp
  · have hne : σ a ≠ σ b := σ.injective.ne h.ne'
    rcases lt_or_gt_of_ne hne with h' | h'
    · simp [h, h.not_gt, h', h'.not_gt]
    · simp [h, h.not_gt, h', h'.not_gt]

theorem beta_perm (σ : Perm (Fin n)) (d e : Fin n → Fˣ) :
    beta c (fun k => d (σ.symm k)) (fun k => e (σ.symm k)) = beta c d e + cross c σ d e := by
  have h₁ : beta c (fun k => d (σ.symm k)) (fun k => e (σ.symm k)) =
      ∑ p : Fin n × Fin n, if σ p.2 < σ p.1 then sy c (d p.1) (e p.2) else 0 := by
    rw [beta, ← Equiv.sum_comp (Equiv.prodCongr σ σ)]
    simp [Equiv.prodCongr_apply]
  have h₂ : cross c σ d e = (∑ p : Fin n × Fin n,
      if p.1 < p.2 ∧ σ p.2 < σ p.1 then sy c (d p.1) (e p.2) else 0) +
      ∑ p : Fin n × Fin n, if p.2 < p.1 ∧ σ p.1 < σ p.2 then -sy c (d p.1) (e p.2) else 0 := by
    have h₃ : (∑ p : Fin n × Fin n,
        if p.1 < p.2 ∧ σ p.2 < σ p.1 then sy c (e p.1) (d p.2) else 0) =
        ∑ p : Fin n × Fin n, if p.2 < p.1 ∧ σ p.1 < σ p.2 then -sy c (d p.1) (e p.2) else 0 := by
      rw [← Equiv.sum_comp (Equiv.prodComm _ _)]
      refine sum_congr rfl fun p _ => ?_
      simp [sy_swap (c := c) (d p.1) (e p.2)]
    rw [cross, ← h₃, ← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    split_ifs <;> simp
  rw [h₁, h₂, beta, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun p _ => pointwise_perm σ p.1 p.2 _

variable (c)

/-- The lift of conjugation by the signed permutation matrix of `σ` to `TorusExt c n`. -/
def torusAct (σ : Perm (Fin n)) : TorusExt c n →* TorusExt c n where
  toFun x := ⟨fun k => x.d (σ.symm k), x.a + gamma0 c σ x.d + signSum c σ x.d⟩
  map_one' := by
    ext1
    · rfl
    · simp [gamma0, signSum]
  map_mul' x y := by
    ext1
    · rfl
    · simp only [TorusExt.mul_a, TorusExt.mul_d, gamma0_mul, signSum_mul]
      rw [beta_perm]
      abel

variable {c}

@[simp] theorem torusAct_d (σ : Perm (Fin n)) (x : TorusExt c n) (k : Fin n) :
    (torusAct c σ x).d k = x.d (σ.symm k) := rfl

theorem torusAct_a (σ : Perm (Fin n)) (x : TorusExt c n) :
    (torusAct c σ x).a = x.a + gamma0 c σ x.d + signSum c σ x.d := rfl

@[simp] theorem torusAct_ofA (σ : Perm (Fin n)) (a : Additive A) :
    torusAct c σ (TorusExt.ofA a) = TorusExt.ofA a := by
  ext1
  · rfl
  · simp [torusAct_a, gamma0, signSum]

@[simp] theorem torusAct_one (x : TorusExt c n) : torusAct c 1 x = x := by
  ext1
  · rfl
  · have h₁ : gamma0 c 1 x.d = 0 := by
      refine sum_eq_zero fun p _ => ite_eq_right ?_
      rintro ⟨h₁, h₂⟩
      exact lt_asymm h₁ h₂
    simp [torusAct_a, h₁, signSum]

end Action

/-! ### The automorphism of a simple reflection -/

section Simple

variable {c : SteinbergSymbol F A} {m : ℕ}

/-- The diagonal sign matrix `ε_i` with `-1` in the positions of the simple root `i`. -/
def eps (i : Fin m) : Fin (m + 1) → Fˣ := fun k => if k = i.castSucc ∨ k = i.succ then -1 else 1

variable (c) in
/-- The lift `h̃_i = (ε_i, c(-1, -1))` of `ε_i`, the square of the lift of the simple
reflection. -/
def htil (i : Fin m) : TorusExt c (m + 1) := ⟨eps i, sy c (-1) (-1)⟩

theorem sy_eps (i : Fin m) (k : Fin (m + 1)) (x : Fˣ) :
    sy c (eps i k) x = if k = i.castSucc ∨ k = i.succ then sy c (-1) x else 0 := by
  unfold eps
  split_ifs <;> simp

/-- The commutator pairing with `ε_i`. -/
theorem kappa_eps (i : Fin m) (e : Fin (m + 1) → Fˣ) :
    kappa c (eps i) e = sy c (-1) (e i.castSucc) + sy c (-1) (e i.succ) := by
  have hsw : beta c e (eps i) = ∑ p : Fin (m + 1) × Fin (m + 1),
      if p.1 < p.2 then -sy c (eps i p.1) (e p.2) else 0 := by
    rw [beta, ← Equiv.sum_comp (Equiv.prodComm _ _)]
    refine sum_congr rfl fun p _ => ?_
    simp [sy_swap (c := c) (eps i p.1) (e p.2)]
  have hk : kappa c (eps i) e = ∑ p : Fin (m + 1) × Fin (m + 1),
      if p.1 = p.2 then 0 else sy c (eps i p.1) (e p.2) := by
    rw [kappa, hsw, beta, ← sum_sub_distrib]
    refine sum_congr rfl fun p _ => ?_
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · simp [h, h.ne, h.not_gt]
    · simp [h]
    · simp [h, h.ne', h.not_gt]
  rw [hk, Fintype.sum_prod_type]
  simp only [sy_eps]
  rw [Fintype.sum_eq_add i.castSucc i.succ (castSucc_ne_succ i)]
  · have hT (k : Fin (m + 1)) : (∑ l : Fin (m + 1),
        if k = l then (0 : Additive A) else if k = i.castSucc ∨ k = i.succ then
          sy c (-1) (e l) else 0) =
        if k = i.castSucc ∨ k = i.succ then
          (∑ l, sy c (-1) (e l)) - sy c (-1) (e k) else 0 := by
      split_ifs with hk
      · have h' : ∀ l, (if k = l then (0 : Additive A) else sy c (-1) (e l)) =
            sy c (-1) (e l) - if k = l then sy c (-1) (e l) else 0 := by
          intro l
          split_ifs <;> simp
        rw [sum_congr rfl (fun l _ => h' l), sum_sub_distrib, sum_ite_eq]
        simp
      · simp
    rw [hT, hT]
    simp only [true_or, or_true, ite_true]
    have h2 : (∑ l, sy c (-1) (e l)) + (∑ l, sy c (-1) (e l)) = 0 := by
      rw [← sum_add_distrib]
      exact sum_eq_zero fun l _ => sy_negOne_add_self _
    have hn₁ := sy_neg_negOne (c := c) (e i.castSucc)
    have hn₂ := sy_neg_negOne (c := c) (e i.succ)
    calc _ = ((∑ l, sy c (-1) (e l)) + (∑ l, sy c (-1) (e l))) +
          (-sy c (-1) (e i.castSucc)) + (-sy c (-1) (e i.succ)) := by abel
      _ = _ := by rw [h2, hn₁, hn₂, zero_add]
  · intro k hk
    have : ¬(k = i.castSucc ∨ k = i.succ) := by tauto
    simp [this]

/-- Conjugation by `h̃_i` changes only the `A`-coordinate. -/
theorem htil_conj (i : Fin m) (y : TorusExt c (m + 1)) :
    htil c i * y * (htil c i)⁻¹ =
      y * TorusExt.ofA (sy c (-1) (y.d i.castSucc) + sy c (-1) (y.d i.succ)) := by
  rw [TorusExt.conj_eq, htil, kappa_eps]


theorem gamma0_simpleSwap (i : Fin m) (e : Fin (m + 1) → Fˣ) :
    gamma0 c (simpleSwap i) e = sy c (e i.castSucc) (e i.succ) := by
  rw [gamma0, Fintype.sum_eq_single (i.castSucc, i.succ)]
  · simp [simpleSwap_castSucc, simpleSwap_succ]
  · rintro ⟨p₁, p₂⟩ hp
    refine ite_eq_right ?_
    rintro ⟨h₁, h₂⟩
    have hiff := simpleSwap_lt_iff i h₁.ne
    have hD := (hiff.mp h₂)
    have hnot : ¬ p₂ < p₁ := lt_asymm h₁
    have hD' : (p₂ = i.succ ∧ p₁ = i.castSucc) ∨ (p₂ = i.castSucc ∧ p₁ = i.succ) := by
      by_contra hc
      exact hnot (hD.mpr hc)
    rcases hD' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hp rfl
    · exact (lt_asymm h₁) (Fin.castSucc_lt_succ (i := i))

theorem signSum_simpleSwap (i : Fin m) (e : Fin (m + 1) → Fˣ) :
    signSum c (simpleSwap i) e = sy c (-1) (e i.succ) := by
  rw [signSum, Fintype.sum_eq_single i.succ]
  · simp [colSign_simpleSwap]
  · intro k hk
    simp [colSign_simpleSwap, hk]

theorem gamma0_simpleSwap_mul (i : Fin m) (σ : Perm (Fin (m + 1))) (e : Fin (m + 1) → Fˣ) :
    gamma0 c (simpleSwap i * σ) e =
      gamma0 c σ e + sy c (e (σ.symm i.castSucc)) (e (σ.symm i.succ)) := by
  set a₀ := σ.symm i.castSucc
  set b₀ := σ.symm i.succ
  have ha₀ : σ a₀ = i.castSucc := σ.apply_symm_apply _
  have hb₀ : σ b₀ = i.succ := σ.apply_symm_apply _
  have hab : a₀ ≠ b₀ := fun h => castSucc_ne_succ i (by rw [← ha₀, ← hb₀, h])
  let D : Fin (m + 1) × Fin (m + 1) → Prop := fun p =>
    (σ p.2 = i.succ ∧ σ p.1 = i.castSucc) ∨ (σ p.2 = i.castSucc ∧ σ p.1 = i.succ)
  have key : ∀ p : Fin (m + 1) × Fin (m + 1),
      (if p.1 < p.2 ∧ (simpleSwap i * σ) p.2 < (simpleSwap i * σ) p.1
        then sy c (e p.1) (e p.2) else 0) =
      (if p.1 < p.2 ∧ σ p.2 < σ p.1 then sy c (e p.1) (e p.2) else 0) +
      (if p.1 < p.2 ∧ D p then (if σ p.2 < σ p.1 then -sy c (e p.1) (e p.2)
        else sy c (e p.1) (e p.2)) else 0) := by
    intro p
    by_cases h₁ : p.1 < p.2
    · have hne : σ p.1 ≠ σ p.2 := σ.injective.ne h₁.ne
      have hiff := simpleSwap_lt_iff i hne
      rw [Perm.mul_apply, Perm.mul_apply]
      by_cases hD : D p
      · have hD' : (σ p.2 = i.succ ∧ σ p.1 = i.castSucc) ∨
            (σ p.2 = i.castSucc ∧ σ p.1 = i.succ) := hD
        by_cases hlt : σ p.2 < σ p.1 <;> simp [h₁, hD, hD', hlt, hiff]
      · have hD' : ¬((σ p.2 = i.succ ∧ σ p.1 = i.castSucc) ∨
            (σ p.2 = i.castSucc ∧ σ p.1 = i.succ)) := hD
        by_cases hlt : σ p.2 < σ p.1 <;> simp [h₁, hD, hD', hlt, hiff]
    · simp [h₁]
  rw [gamma0, sum_congr rfl (fun p _ => key p), sum_add_distrib, ← gamma0]
  congr 1
  rw [Fintype.sum_eq_add (a₀, b₀) (b₀, a₀) (by simp [hab])]
  · have hD₁ : D (a₀, b₀) := Or.inl ⟨hb₀, ha₀⟩
    have hD₂ : D (b₀, a₀) := Or.inr ⟨ha₀, hb₀⟩
    have hlt₁ : ¬ σ b₀ < σ a₀ := by
      rw [ha₀, hb₀]; exact (Fin.castSucc_lt_succ (i := i)).not_gt
    have hlt₂ : σ a₀ < σ b₀ := by rw [ha₀, hb₀]; exact Fin.castSucc_lt_succ
    rcases lt_or_gt_of_ne hab with h | h
    · simp [hD₁, hD₂, hlt₁, h, h.not_gt]
    · simp [hD₁, hD₂, hlt₂, h, h.not_gt, sy_swap (c := c) (e a₀) (e b₀)]
  · rintro ⟨p₁, p₂⟩ ⟨hp₁, hp₂⟩
    refine ite_eq_right ?_
    rintro ⟨-, hD | hD⟩
    · apply hp₁
      rw [Prod.mk.injEq]
      exact ⟨σ.injective (hD.2.trans ha₀.symm), σ.injective (hD.1.trans hb₀.symm)⟩
    · apply hp₂
      rw [Prod.mk.injEq]
      exact ⟨σ.injective (hD.2.trans hb₀.symm), σ.injective (hD.1.trans ha₀.symm)⟩

theorem signSum_simpleSwap_mul (i : Fin m) (σ : Perm (Fin (m + 1))) (e : Fin (m + 1) → Fˣ) :
    signSum c (simpleSwap i * σ) e = signSum c σ e +
      if σ.symm i.succ < σ.symm i.castSucc then sy c (-1) (e (σ.symm i.castSucc))
      else sy c (-1) (e (σ.symm i.succ)) := by
  set a₀ := σ.symm i.castSucc
  set b₀ := σ.symm i.succ
  have ha₀ : σ a₀ = i.castSucc := σ.apply_symm_apply _
  have hb₀ : σ b₀ = i.succ := σ.apply_symm_apply _
  have hab : a₀ ≠ b₀ := fun h => castSucc_ne_succ i (by rw [← ha₀, ← hb₀, h])
  simp only [signSum, colSign_simpleSwap_mul, sy_mul_left, sum_add_distrib]
  congr 1
  rw [Fintype.sum_eq_add b₀ a₀ hab.symm]
  · rcases lt_or_gt_of_ne hab with h | h
    · have h2 : σ.symm i.castSucc < b₀ := h
      have h3 : ¬ σ.symm i.succ < a₀ := h.not_gt
      have h4 : ¬ b₀ < a₀ := h.not_gt
      simp [ha₀, hb₀, h2, h3, h4, castSucc_ne_succ]
    · have h2 : ¬ σ.symm i.castSucc < b₀ := h.not_gt
      have h3 : σ.symm i.succ < a₀ := h
      simp [ha₀, hb₀, h2, h3, h, castSucc_ne_succ]
  · intro k ⟨hk₁, hk₂⟩
    have h₁ : σ k ≠ i.succ := fun h => hk₁ (σ.injective (h.trans hb₀.symm))
    have h₂ : σ k ≠ i.castSucc := fun h => hk₂ (σ.injective (h.trans ha₀.symm))
    simp [h₁, h₂]

theorem simpleSwap_mul_symm_castSucc (i : Fin m) (σ : Perm (Fin (m + 1))) :
    (simpleSwap i * σ).symm i.castSucc = σ.symm i.succ := by
  show σ.symm ((simpleSwap i).symm i.castSucc) = _
  rw [simpleSwap_symm, simpleSwap_castSucc]

theorem simpleSwap_mul_symm_succ (i : Fin m) (σ : Perm (Fin (m + 1))) :
    (simpleSwap i * σ).symm i.succ = σ.symm i.castSucc := by
  show σ.symm ((simpleSwap i).symm i.succ) = _
  rw [simpleSwap_symm, simpleSwap_succ]

/-- The automorphism of a simple reflection `s_i` composed with the automorphism of `σ` is the
automorphism of `s_i σ`, followed by conjugation by `h̃_i` when `σ⁻¹` inverts the simple root. -/
theorem torusAct_simpleSwap_comp (i : Fin m) (σ : Perm (Fin (m + 1))) (x : TorusExt c (m + 1)) :
    torusAct c (simpleSwap i) (torusAct c σ x) =
      if σ.symm i.succ < σ.symm i.castSucc then
        htil c i * torusAct c (simpleSwap i * σ) x * (htil c i)⁻¹
      else torusAct c (simpleSwap i * σ) x := by
  set a₀ := σ.symm i.castSucc
  set b₀ := σ.symm i.succ
  have hA : (torusAct c (simpleSwap i) (torusAct c σ x)).a =
      (torusAct c (simpleSwap i * σ) x).a + sy c (-1) (x.d b₀) -
        (if b₀ < a₀ then sy c (-1) (x.d a₀) else sy c (-1) (x.d b₀)) := by
    rw [torusAct_a, torusAct_a, torusAct_a, gamma0_simpleSwap, signSum_simpleSwap,
      gamma0_simpleSwap_mul, signSum_simpleSwap_mul]
    simp only [torusAct_d]
    abel
  split_ifs with hinv
  · rw [htil_conj]
    ext1
    · simp only [TorusExt.mul_d, TorusExt.ofA_d, mul_one]
      rfl
    · rw [TorusExt.mul_ofA_a, hA, ite_eq_left hinv, torusAct_d, torusAct_d,
        simpleSwap_mul_symm_castSucc, simpleSwap_mul_symm_succ, sub_eq_add_neg, sy_neg_negOne]
      abel
  · ext1
    · rfl
    · rw [hA, ite_eq_right hinv]
      abel

/-- `h̃_i` is fixed by the automorphism of its own simple reflection. -/
theorem torusAct_simpleSwap_htil (i : Fin m) :
    torusAct c (simpleSwap i) (htil c i) = htil c i := by
  ext1
  · funext k
    simp only [torusAct_d, htil, eps, simpleSwap_symm]
    by_cases h₁ : k = i.castSucc
    · subst h₁; simp [simpleSwap_castSucc]
    · by_cases h₂ : k = i.succ
      · subst h₂; simp [simpleSwap_succ]
      · rw [simpleSwap, Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  · rw [torusAct_a, gamma0_simpleSwap, signSum_simpleSwap]
    simp only [htil, eps, true_or, or_true, ite_true]
    rw [sy_self, add_assoc, sy_negOne_right_add_self, add_zero]

/-! ### Vectors supported on an adjacent pair -/

/-- The diagonal vector with `t` in position `i.castSucc` and `t⁻¹` in position `i.succ`. -/
def dpair (i : Fin m) (t : Fˣ) : Fin (m + 1) → Fˣ :=
  fun k => if k = i.castSucc then t else if k = i.succ then t⁻¹ else 1

@[simp] theorem dpair_castSucc (i : Fin m) (t : Fˣ) : dpair i t i.castSucc = t := by
  simp [dpair]

@[simp] theorem dpair_succ (i : Fin m) (t : Fˣ) : dpair i t i.succ = t⁻¹ := by
  simp [dpair, (castSucc_ne_succ i).symm]

theorem dpair_of_ne (i : Fin m) (t : Fˣ) {k : Fin (m + 1)} (h₁ : k ≠ i.castSucc)
    (h₂ : k ≠ i.succ) : dpair i t k = 1 := by
  simp [dpair, h₁, h₂]

theorem eps_eq_dpair (i : Fin m) : eps i = dpair (F := F) i (-1) := by
  funext k
  by_cases h₁ : k = i.castSucc
  · subst h₁; simp [eps]
  · by_cases h₂ : k = i.succ
    · subst h₂; simp [eps]
    · simp [eps, dpair, h₁, h₂]

theorem lt_succ_iff_of_ne (i : Fin m) (p : Fin (m + 1)) :
    p < i.succ ↔ p < i.castSucc ∨ p = i.castSucc := by
  simp only [Fin.lt_def, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
  omega

theorem succ_lt_iff_of_ne (i : Fin m) (p : Fin (m + 1)) :
    i.castSucc < p ↔ i.succ < p ∨ p = i.succ := by
  simp only [Fin.lt_def, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
  omega

theorem beta_dpair_left (i : Fin m) (t : Fˣ) (e : Fin (m + 1) → Fˣ) :
    beta c (dpair i t) e = -sy c t (e i.castSucc) := by
  rw [beta, Fintype.sum_prod_type, Fintype.sum_eq_add i.castSucc i.succ (castSucc_ne_succ i)]
  · simp only [dpair_castSucc, dpair_succ, sy_inv_left]
    rw [← sum_add_distrib, Fintype.sum_eq_single i.castSucc]
    · simp
    · intro p hp
      have := lt_succ_iff_of_ne i p
      by_cases h : p < i.castSucc
      · simp [h, this.mpr (Or.inl h)]
      · have h' : ¬ p < i.succ := fun h' => (this.mp h').elim h hp
        simp [h, h']
  · intro k ⟨h₁, h₂⟩
    simp [dpair_of_ne i t h₁ h₂]

theorem beta_dpair_right (i : Fin m) (t : Fˣ) (e : Fin (m + 1) → Fˣ) :
    beta c e (dpair i t) = sy c (e i.succ) t := by
  rw [beta, Fintype.sum_prod_type_right, Fintype.sum_eq_add i.castSucc i.succ
    (castSucc_ne_succ i)]
  · simp only [dpair_castSucc, dpair_succ, sy_inv_right]
    rw [← sum_add_distrib, Fintype.sum_eq_single i.succ]
    · simp
    · intro p hp
      have := succ_lt_iff_of_ne i p
      by_cases h : i.succ < p
      · simp [h, this.mpr (Or.inl h)]
      · have h' : ¬ i.castSucc < p := fun h' => (this.mp h').elim h hp
        simp [h, h']
  · intro k ⟨h₁, h₂⟩
    simp [dpair_of_ne i t h₁ h₂]

theorem gamma0_pair (σ : Perm (Fin (m + 1))) (j : Fin m) (e : Fin (m + 1) → Fˣ)
    (he : ∀ k, k ≠ j.castSucc → k ≠ j.succ → e k = 1) :
    gamma0 c σ e =
      if σ j.succ < σ j.castSucc then sy c (e j.castSucc) (e j.succ) else 0 := by
  rw [gamma0, Fintype.sum_eq_single (j.castSucc, j.succ)]
  · simp
  · rintro ⟨p₁, p₂⟩ hp
    rw [ite_eq_right_iff]
    rintro ⟨h₁, _⟩
    dsimp only
    by_cases hp₁ : p₁ = j.castSucc ∨ p₁ = j.succ
    · by_cases hp₂ : p₂ = j.castSucc ∨ p₂ = j.succ
      · exfalso
        rcases hp₁ with rfl | rfl <;> rcases hp₂ with rfl | rfl
        · exact lt_irrefl _ h₁
        · exact hp rfl
        · exact (lt_asymm h₁) (Fin.castSucc_lt_succ (i := j))
        · exact lt_irrefl _ h₁
      · push Not at hp₂
        simp [he p₂ hp₂.1 hp₂.2]
    · push Not at hp₁
      simp [he p₁ hp₁.1 hp₁.2]

theorem signSum_pair (σ : Perm (Fin (m + 1))) (j : Fin m) (e : Fin (m + 1) → Fˣ)
    (he : ∀ k, k ≠ j.castSucc → k ≠ j.succ → e k = 1) :
    signSum c σ e = sy c (colSign σ j.castSucc) (e j.castSucc) +
      sy c (colSign σ j.succ) (e j.succ) := by
  rw [signSum, Fintype.sum_eq_add j.castSucc j.succ (castSucc_ne_succ j)]
  intro k ⟨h₁, h₂⟩
  simp [he k h₁ h₂]

end Simple

end Langlands.KazhdanPatterson.Matsumoto
