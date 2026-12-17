import Langlands.Representation.NormalizedIntertwining.BlockDiagonalStages
import Langlands.Group.GL.BlockShapeLabels
import Mathlib.Data.Fin.Tuple.Sort

/-! # The two orders on the weight spaces of an inducing Levi -/

noncomputable section

namespace Langlands.Endoscopy.TwistedGL

open GeneralLinear Geometric NormalizedIntertwining

variable {n : ℕ}

/-- Numerical data of the summands `φ i j ⊠ S_(degree i j)` on the Levi of `B`.
Each copy is counted separately. -/
structure Strings (B : BlockShape n) where
  count : Fin B.length → ℕ
  degree : ∀ i, Fin (count i) → ℕ
  dimension : ∀ i, Fin (count i) → ℕ
  degree_pos : ∀ i j, 0 < degree i j
  dimension_pos : ∀ i j, 0 < dimension i j
  rank : ∀ i, ∑ j, degree i j * dimension i j = B.size i

/-- Effect of the pinned twist on the coordinate Weyl group. -/
def thetaWeyl (u : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  Fin.revPerm * u * Fin.revPerm

namespace Strings

variable {B : BlockShape n} (A : Strings B)

/-- An occurrence of a weight in block `i`, with zero-based string position. -/
abbrev Position (i : Fin B.length) := (j : Fin (A.count i)) × Fin (A.degree i j)

/-- Twice the exponent, so half-integral exponents need no rounding. -/
def weight (i : Fin B.length) (x : A.Position i) : ℤ :=
  (A.degree i x.1 : ℤ) - 1 - 2 * (x.2.val : ℤ)

/-- The distinct doubled exponents occurring in the block. -/
def support (i : Fin B.length) : Finset ℤ := Finset.univ.image (A.weight i)

/-- The dimension of the sum over summands with the given doubled exponent. -/
def width (i : Fin B.length) (a : ℤ) : ℕ :=
  ∑ x : A.Position i with A.weight i x = a, A.dimension i x.1

/-- Decreasing enumeration of the distinct doubled exponents. -/
def levels (i : Fin B.length) : Fin (A.support i).card ≃ ↥(A.support i) :=
  Fin.revPerm.trans ((A.support i).orderIsoOfFin rfl).toEquiv

/-- The refinement in each outer block by distinct, decreasing exponents. -/
def rows : BlockRefinement B := fun i =>
  { length := (A.support i).card
    size := fun j => A.width i (A.levels i j)
    positive := by
      intro j
      obtain ⟨x, hx, h⟩ := Finset.mem_image.mp (A.levels i j).property
      exact Finset.sum_pos (fun y _ => A.dimension_pos i y.1)
        ⟨x, Finset.mem_filter.mpr ⟨hx, h⟩⟩
    sum_eq := by
      have h : ∀ x ∈ (Finset.univ : Finset (A.Position i)), A.weight i x ∈ A.support i :=
        fun x hx => Finset.mem_image_of_mem _ hx
      refine ((A.levels i).sum_comp (fun a => A.width i a.val)).trans ?_
      refine ((A.support i).sum_attach (A.width i)).trans ?_
      refine (Finset.sum_fiberwise_of_maps_to h (fun x => A.dimension i x.1)).trans ?_
      rw [Fintype.sum_sigma]
      simpa using A.rank i }

/-- `P₁` uses outer index first and decreasing exponent second. -/
abbrev first : BlockShape n := B.flatten A.rows

/-- The outer index and level index of a block in the first order. -/
def label (k : Fin A.first.length) := (B.flattenBlockEquiv A.rows).symm k

/-- Doubled exponents in the first order. -/
def exponent (k : Fin A.first.length) : ℤ :=
  (A.levels (A.label k).1 (A.label k).2).val

/-- Read the labels of the first order in the second order. Ties retain their
first order, hence increasing outer index. -/
def secondOrder : Equiv.Perm (Fin A.first.length) := Tuple.sort fun k => -A.exponent k

/-- `P₂` uses decreasing exponent first and outer index second. -/
abbrev second : BlockShape n := A.first.permute A.secondOrder

/-- The block permutation for the quotient internal to the original Levi. -/
def reversal : Equiv.Perm (Fin A.first.length) :=
  blockDiagonalPermutation B A.rows (fun _ => Fin.revPerm)

/-- Coordinate permutation of the internal long element. -/
def w₁ : Equiv.Perm (Fin n) := A.first.blockPermutation A.reversal⁻¹

/-- Coordinate permutation from the second standard Levi to the first. -/
def w₂ : Equiv.Perm (Fin n) := (A.first.blockPermutation A.secondOrder)⁻¹

/-- The outer block permutation takes the reversed shape to the original one
and matches the dimensions of the opposite weight spaces. -/
def Matches (σ : Equiv.Perm (Fin B.length)) : Prop :=
  permutedShape B.reverse σ = B ∧
  ∀ i a, A.width (σ⁻¹ i).rev (-a) = A.width i a

/-- Coordinate permutation from the twisted outer Levi to the original one. -/
def outer (B : BlockShape n) (σ : Equiv.Perm (Fin B.length)) : Equiv.Perm (Fin n) :=
  B.reverse.blockPermutation σ⁻¹

/-- The Weyl element on the sorted standard module. -/
def wPrime (σ : Equiv.Perm (Fin B.length)) : Equiv.Perm (Fin n) :=
  A.w₂⁻¹ * outer B σ * thetaWeyl A.w₂

end Strings
end Langlands.Endoscopy.TwistedGL
