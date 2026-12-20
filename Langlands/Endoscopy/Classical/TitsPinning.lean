import Langlands.Endoscopy.Classical.TitsMatrix
import Mathlib.LinearAlgebra.Matrix.StdBasis

/-! # Products of pinned simple representatives in the classical groups -/

noncomputable section

namespace Langlands.Endoscopy.ClassicalTits

universe u

variable {n : ℕ} {k : Kind}

/-- Simple roots in the connected group, with positions numbered from zero. -/
inductive Simple (k : Kind) (n : ℕ) where
  | adjacent (i j : Fin n) (h : i.val + 1 = j.val)
  | terminal (i : Fin n) (hi : i.val + 1 = n) (hk : k = .odd ∨ k = .symplectic)
  | fork (i j : Fin n) (h : i.val + 1 = j.val) (hj : j.val + 1 = n) (hk : k = .even)

def Signed.identity (n : ℕ) : Signed n := ⟨Equiv.refl _, fun _ => false⟩

def Simple.reflection : Simple k n → Signed n
  | .adjacent i j _ => ⟨Equiv.swap i j, fun _ => false⟩
  | .terminal i _ _ => ⟨Equiv.refl _, fun l => decide (l = i)⟩
  | .fork i j _ _ _ => ⟨Equiv.swap i j, fun l => decide (l = i ∨ l = j)⟩

def word (L : List (Simple k n)) : Signed n :=
  L.foldr (fun s w => s.reflection.comp w) (Signed.identity n)

def Reduced (w : Signed n) (L : List (Simple k n)) : Prop :=
  word L = w ∧ ∀ L' : List (Simple k n), word L' = w → L.length ≤ L'.length

/-- The component bit in the orthogonal case. -/
def outside (k : Kind) (w : Signed n) : Prop := k = .even ∧ w.flips.card % 2 = 1

instance (k : Kind) (w : Signed n) : Decidable (outside k w) := by unfold outside; infer_instance

/-- The action of the specified middle swap (the identity for rank zero). -/
def swapLast (n : ℕ) : Signed n := ⟨Equiv.refl _, fun i => decide (i.val + 1 = n)⟩

/-- `w_T ε⁻¹` in the outer case. -/
def connectedPart (k : Kind) (w : Signed n) : Signed n :=
  if outside k w then w.comp (swapLast n) else w

abbrev Square (k : Kind) (n : ℕ) (K : Type u) := Matrix (Coord k n) (Coord k n) K

variable (K : Type u) [Field K]

/-- The positive root vectors in the splitting of AGIKMS A.3. -/
def Simple.vector : Simple k n → Square k n K
  | .adjacent i j _ =>
    Matrix.single (left k i) (left k j) 1 -
      if k = .linear then 0 else Matrix.single (left k j).rev (left k i).rev 1
  | .terminal i _ _ =>
    if h : k = .odd then
      let c : Coord k n := ⟨n, by simp [h, Kind.dim]; omega⟩
      Matrix.single (left k i) c 1 - Matrix.single c (left k i).rev 1
    else Matrix.single (left k i) (left k i).rev 1
  | .fork i j _ _ _ =>
    Matrix.single (left k i) (left k j).rev 1 - Matrix.single (left k j) (left k i).rev 1

/-- The short simple root of odd SO has coroot `2eᵢ`. -/
def Simple.opposite (s : Simple k n) : Square k n K :=
  match s with
  | .terminal _ _ _ => if k = .odd then (2 : K) • (s.vector K).transpose else (s.vector K).transpose
  | _ => (s.vector K).transpose

/-- Exponential polynomial for a matrix with cube zero. -/
def expTwo (X : Square k n K) : Square k n K := 1 + X + (2 : K)⁻¹ • (X * X)

def Simple.pinned (s : Simple k n) : Square k n K :=
  expTwo K (s.vector K) * expTwo K (-s.opposite K) * expTwo K (s.vector K)

/-- Rightmost factor. In the outer case it exchanges exactly the two
middle axes of the split form. -/
def componentMatrix (k : Kind) (w : Signed n) : Square k n K :=
  if outside k w then
    fun i j => if (if j.val + 1 = n ∨ j.val = n then j.rev else j) = i then 1 else 0
  else 1

/-- Existence and independence for reduced products of the pinned matrices,
with the component factor on the right. -/
def PinnedMatrixStatement : Prop :=
  ∀ (k : Kind) (n : ℕ) (w : Signed n), w.valid k →
    (∃ L : List (Simple k n), Reduced (connectedPart k w) L) ∧
    ∀ (K : Type u) [Field K] [CharZero K] (L : List (Simple k n)),
      Reduced (connectedPart k w) L →
      matrix k K w = (L.map (Simple.pinned K)).prod * componentMatrix K k w

end Langlands.Endoscopy.ClassicalTits
