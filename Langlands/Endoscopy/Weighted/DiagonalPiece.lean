import Langlands.Endoscopy.Weighted.DiagonalSections

/-! # Homogeneous expressions on the two charts of a diagonal pencil -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.DiagonalPencil
open MvPolynomial

set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

universe u
variable {k K : Type u} [Field k] [Finite k] [Field K] [Algebra k K] [Finite K]
    {n : ℕ} (P : DiagonalPencil k K n)

/-- The two dehomogenizations of a homogeneous expression of the indicated degree. -/
inductive Piece (s r : Bool) : ℕ → P.Patch s → P.Patch r → Prop
  | constant (c : K) : Piece s r 0 (algebraMap K _ c) (algebraMap K _ c)
  | first : Piece s r 1 ((P.chart s).t n) 1
  | second : Piece s r 1 1 ((P.chart r).t n)
  | root (σ : Gal(K/k)) : Piece s r 1 ((P.chart s).z n σ) ((P.chart r).z n σ)
  | add {m x y u v} : Piece s r m x y → Piece s r m u v → Piece s r m (x + u) (y + v)
  | mul {m d x y u v} : Piece s r m x y → Piece s r d u v → Piece s r (m + d) (x * u) (y * v)

namespace Piece
variable {P} {s r : Bool} {m : ℕ} {x : P.Patch s} {y : P.Patch r}

theorem symm (h : P.Piece s r m x y) : P.Piece r s m y x := by
  induction h with
  | constant c => exact constant c
  | first => exact second
  | second => exact first
  | root σ => exact root σ
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b

theorem representative (h : P.Piece s r m x y) :
    ∃ p : MvPolynomial (Option Gal(K/k)) K, p.totalDegree ≤ m ∧
      Ideal.Quotient.mk ((P.chart s).relations n) p = x := by
  induction h with
  | constant c => exact ⟨C c, (totalDegree_C _).le, rfl⟩
  | first => exact ⟨X none, (totalDegree_X _).le, rfl⟩
  | second => exact ⟨1, by simp, map_one _⟩
  | root σ => exact ⟨X (some σ), (totalDegree_X _).le, rfl⟩
  | add _ _ a b =>
    obtain ⟨p, hp, rfl⟩ := a
    obtain ⟨q, hq, rfl⟩ := b
    exact ⟨p + q, (totalDegree_add _ _).trans (max_le hp hq), map_add _ _ _⟩
  | mul _ _ a b =>
    obtain ⟨p, hp, rfl⟩ := a
    obtain ⟨q, hq, rfl⟩ := b
    exact ⟨p * q, (totalDegree_mul _ _).trans (Nat.add_le_add hp hq), map_mul _ _ _⟩

theorem overlap (h : P.Piece s r m x y) (e : s ≠ r) :
    P.inside r y = P.cross e x * P.inside r ((P.chart r).t n) ^ m := by
  induction h with
  | constant c => simp
  | first => rw [map_one, cross_t, pow_one, mul_comm, mul_reciprocal]
  | second => simp
  | root σ => rw [cross_z, pow_one, mul_assoc, mul_comm (P.reciprocal r), mul_reciprocal, mul_one]
  | add _ _ a b => rw [map_add, map_add, a, b, add_mul]
  | mul _ _ a b => rw [map_mul, map_mul, a, b, pow_add, mul_mul_mul_comm]

theorem glues {a : P.rationalPatch s} {b : P.rationalPatch r}
    (h : P.Piece s r m a.val b.val) (e : s ≠ r) : P.Glues e m a b := by
  apply Subtype.ext
  change P.inside r b.val = P.changeChart e (P.inside s a.val) * P.inside r ((P.chart r).t n) ^ m
  rw [changeChart_inside, h.overlap e]

theorem constant_mul (h : P.Piece s r m x y) (c : K) :
    P.Piece s r m (algebraMap K _ c * x) (algebraMap K _ c * y) := by
  simpa only [zero_add] using (constant c).mul h

theorem pow (h : P.Piece s r m x y) (j : ℕ) : P.Piece s r (m * j) (x ^ j) (y ^ j) := by
  induction j with
  | zero => simpa using (constant (P := P) (s := s) (r := r) 1)
  | succ j ih => rw [Nat.mul_succ, pow_succ, pow_succ]; exact ih.mul h

theorem pad (h : P.Piece s r m x y) (j : ℕ) :
    P.Piece s r (m + j) x (y * (P.chart r).t n ^ j) := by
  simpa only [one_mul, one_pow, mul_one] using h.mul (second.pow j)

theorem zero : P.Piece s r m 0 0 := by
  simpa using (constant (P := P) (s := s) (r := r) 0).pad m

theorem sum {ι : Type*} {S : Finset ι} {a : ι → P.Patch s} {b : ι → P.Patch r}
    (h : ∀ i ∈ S, P.Piece s r m (a i) (b i)) :
    P.Piece s r m (∑ i ∈ S, a i) (∑ i ∈ S, b i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (zero (P := P) (s := s) (r := r) (m := m))
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem galois (h : P.Piece s r m x y) (τ : Gal(K/k)) :
    P.Piece s r m (P.transport s τ x) (P.transport r τ y) := by
  induction h with
  | constant c => rw [transport_base, transport_base]; exact constant _
  | first => rw [transport_t, map_one]; exact first
  | second => rw [transport_t, map_one]; exact second
  | root σ => rw [transport_z, transport_z]; exact root _
  | add _ _ a b => rw [map_add, map_add]; exact a.add b
  | mul _ _ a b => rw [map_mul, map_mul]; exact a.mul b

theorem trace (h : P.Piece s r m x y) :
    P.Piece s r m ((P.descent s).trace x).val ((P.descent r).trace y).val :=
  sum (S := Finset.univ) (a := fun τ => P.transport s τ x) (b := fun τ => P.transport r τ y)
    fun τ _ => h.galois τ

theorem deck (h : P.Piece s r m x y) (ξ : rootsOfUnity n K) :
    P.Piece s r m (P.scale s ξ x) (P.scale r ξ y) := by
  induction h with
  | constant c => rw [AlgHom.commutes, AlgHom.commutes]; exact constant _
  | first => rw [scale_t, map_one]; exact first
  | second => rw [scale_t, map_one]; exact second
  | root σ => rw [scale_z, scale_z]; exact (root σ).constant_mul _
  | add _ _ a b => rw [map_add, map_add]; exact a.add b
  | mul _ _ a b => rw [map_mul, map_mul]; exact a.mul b

end Piece

/-- Rational sections represented by homogeneous expressions. -/
def boundedSections (m : ℕ) : Submodule k P.Pair where
  carrier := {z | P.Piece true false m z.1.val z.2.val}
  zero_mem' := Piece.zero
  add_mem' := fun {_ _} h h' => Piece.add h h'
  smul_mem' := by
    intro c z h
    change P.Piece true false m (c • z.1.val) (c • z.2.val)
    rw [Algebra.smul_def c z.1.val, Algebra.smul_def c z.2.val,
      IsScalarTower.algebraMap_apply k K (P.Patch true),
      IsScalarTower.algebraMap_apply k K (P.Patch false)]
    exact Piece.constant_mul h (algebraMap k K c)

theorem boundedSections_le (m : ℕ) : P.boundedSections m ≤ P.sections m :=
  fun z hz => Piece.glues (a := z.1) (b := z.2) hz (by decide)

theorem onPair_bounded (ξ : rootsOfUnity n K) {m : ℕ} {z : P.Pair} (hz : z ∈ P.boundedSections m) :
    P.onPair ξ z ∈ P.boundedSections m :=
  Piece.deck (x := z.1.val) (y := z.2.val) hz ξ

end Langlands.Endoscopy.Weighted.DiagonalPencil
