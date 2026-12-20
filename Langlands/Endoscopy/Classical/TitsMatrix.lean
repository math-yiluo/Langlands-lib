import Mathlib.LinearAlgebra.Matrix.Diagonal
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Basic

/-! # Classical monomial representatives and the returning coroots -/

noncomputable section

namespace Langlands.Endoscopy.ClassicalTits

universe u

/-- `linear` uses all `n` diagonal coordinates, including the central direction.
`even` permits the diagram involution of the full orthogonal group. -/
inductive Kind where
  | linear | odd | symplectic | even
  deriving DecidableEq

def Kind.dim (k : Kind) (n : ℕ) : ℕ :=
  match k with
  | .linear => n
  | .odd => 2 * n + 1
  | .symplectic | .even => 2 * n

abbrev Lattice (n : ℕ) := Fin n → ℤ

/-- Source indexing, so `e i` maps to `±e (perm i)`. -/
@[ext] structure Signed (n : ℕ) where
  perm : Equiv.Perm (Fin n)
  flip : Fin n → Bool

variable {n : ℕ}

namespace Signed

def valid (w : Signed n) (k : Kind) : Prop := k = .linear → ∀ i, w.flip i = false

def comp (b a : Signed n) : Signed n where
  perm := a.perm.trans b.perm
  flip i := (a.flip i) ^^ (b.flip (a.perm i))

def flips (w : Signed n) : Finset (Fin n) := Finset.univ.filter fun i => w.flip i

/-- The simultaneous action on roots and coroots in the coordinate bases. -/
def act (w : Signed n) : Lattice n →+ Lattice n where
  toFun x i := if w.flip (w.perm.symm i) then -x (w.perm.symm i) else x (w.perm.symm i)
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp; split <;> simp [add_comm]

end Signed

def axis (i : Fin n) : Lattice n := Pi.single i 1

/-- Positive absolute coroots. The short root in type B gives twice a coordinate. -/
def positive (k : Kind) (n : ℕ) : Finset (Lattice n) :=
  let pairs := (Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2
  let diffs := pairs.image fun p => axis p.1 - axis p.2
  let sums := pairs.image fun p => axis p.1 + axis p.2
  match k with
  | .linear => diffs
  | .even => diffs ∪ sums
  | .odd => diffs ∪ sums ∪ Finset.univ.image (fun i : Fin n => axis i + axis i)
  | .symplectic => diffs ∪ sums ∪ Finset.univ.image (axis (n := n))

/-- Source coordinates for the sign pattern `+,-,+`. -/
def returning (k : Kind) (a b : Signed n) : Finset (Lattice n) :=
  (positive k n).filter fun r => -a.act r ∈ positive k n ∧ b.act (a.act r) ∈ positive k n

def defect (k : Kind) (a b : Signed n) : Lattice n := ∑ r ∈ returning k a b, r

variable (k : Kind)

abbrev Coord (k : Kind) (n : ℕ) := Fin (k.dim n)

def left (i : Fin n) : Coord k n := ⟨i.val, by cases k <;> simp [Kind.dim] <;> omega⟩

/-- Row occupied by the nonzero entry of a column. -/
def row (w : Signed n) (j : Coord k n) : Coord k n :=
  if h : j.val < n then
    let i : Fin n := ⟨j.val, h⟩
    if w.flip i then (left k (w.perm i)).rev else left k (w.perm i)
  else if h' : j.rev.val < n then
    let i : Fin n := ⟨j.rev.val, h'⟩
    if w.flip i then left k (w.perm i) else (left k (w.perm i)).rev
  else j

/-- Each pair of distinct indices contributes a sign for each crossing
in which `i` moves from the smaller absolute position to the larger one. -/
def crossings (w : Signed n) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun j =>
    (i < j ∧ (w.flip i = true ∨ w.perm j < w.perm i)) ∨
    (j < i ∧ w.flip j = true ∧ w.perm j < w.perm i)).card

variable (K : Type u) [Field K]

def leading (w : Signed n) (i : Fin n) : K :=
  (-1 : K) ^ crossings w i *
    (if w.flip i then match k with
      | .odd => -2
      | .symplectic => -1
      | _ => 1
    else 1)

def coeff (w : Signed n) (j : Coord k n) : K :=
  if h : j.val < n then leading k K w ⟨j.val, h⟩
  else if h' : j.rev.val < n then
    let i : Fin n := ⟨j.rev.val, h'⟩
    (if k = .symplectic ∧ w.flip i then -1 else 1) * (leading k K w i)⁻¹
  else (-1 : K) ^ w.flips.card

/-- Monomial formula in the split basis of AGIKMS A.3. -/
def matrix (w : Signed n) : Matrix (Coord k n) (Coord k n) K :=
  fun i j => if row k w j = i then coeff k K w j else 0

/-- Exponents in the defining representation, including opposite weights. -/
def exponent (x : Lattice n) (j : Coord k n) : ℤ :=
  if h : j.val < n then x ⟨j.val, h⟩
  else if h' : j.rev.val < n then -x ⟨j.rev.val, h'⟩
  else 0

def torus (x : Lattice n) (t : Kˣ) : Matrix (Coord k n) (Coord k n) K :=
  Matrix.diagonal fun j => (t : K) ^ exponent k x j

/-- The source-side form of the Langlands–Shelstad factor for the explicit
matrices. Identification with reduced products is a separate assertion. -/
def MatrixProductStatement : Prop :=
  ∀ (k : Kind) (n : ℕ) (K : Type u) [Field K] [CharZero K] (a b : Signed n),
    a.valid k → b.valid k →
    matrix k K b * matrix k K a = matrix k K (b.comp a) * torus k K (defect k a b) (-1)

end Langlands.Endoscopy.ClassicalTits
