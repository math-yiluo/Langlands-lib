import Langlands.Representation.NormalizedIntertwining.BlockDiagonalStages
import Langlands.Representation.NormalizedIntertwining.RefinementInversions
import Langlands.Representation.Parabolic.ThreeBlockRefinementGeometry

/-!
# Flat permutations for the two bracketings of three blocks
-/

set_option autoImplicit false

namespace Langlands.Shahidi

open GeneralLinear Geometric NormalizedIntertwining Parabolic

variable (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)

local notation "D₁" => twoBlocks (a + b) c (Nat.add_pos_left ha b) hc
local notation "D₂" => twoBlocks a (b + c) ha (Nat.add_pos_left hb c)
local notation "R₁" => rightRefinement a b c ha hb hc
local notation "R₂" => leftRefinement a b c ha hb hc

/-- Flattening the bracketing \((AB)C\) gives the ordered three-block shape. -/
theorem flatten_rightRefinement :
    (D₁).flatten R₁ = threeBlocksRight a b c ha hb hc := by
  refine BlockShape.ext_of_size rfl ?_
  intro i
  fin_cases i <;> rfl

/-- Flattening the bracketing \(A(BC)\) gives the ordered three-block shape. -/
theorem flatten_leftRefinement :
    (D₂).flatten R₂ = threeBlocks a b c ha hb hc := by
  refine BlockShape.ext_of_size rfl ?_
  intro i
  fin_cases i <;> rfl

theorem flattenBlockEquiv_rightRefinement :
    (D₁).flattenBlockEquiv R₁ = rightLabelEquiv a b c ha hb hc := by
  apply Equiv.ext
  rintro ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> rfl

theorem flattenBlockEquiv_leftRefinement :
    (D₂).flattenBlockEquiv R₂ = leftLabelEquiv a b c ha hb hc := by
  apply Equiv.ext
  rintro ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> rfl

/-- In the bracketing \((AB)C\), exchange the factors of \(AB\). -/
def firstPairSwapFamily : ∀ i : Fin 2, Equiv.Perm (Fin ((R₁ i).length)) :=
  Fin.cases (motive := fun i : Fin 2 => Equiv.Perm (Fin ((R₁ i).length)))
    (Equiv.swap (α := Fin 2) 0 1) (Fin.cases (Equiv.refl (Fin 1)) finZeroElim)

/-- In the bracketing \(A(BC)\), exchange the factors of \(BC\). -/
def lastPairSwapFamily : ∀ i : Fin 2, Equiv.Perm (Fin ((R₂ i).length)) :=
  Fin.cases (motive := fun i : Fin 2 => Equiv.Perm (Fin ((R₂ i).length)))
    (Equiv.refl (Fin 1)) (Fin.cases (Equiv.swap (α := Fin 2) 0 1) finZeroElim)

/-- The first block-diagonal swap is the adjacent transposition of positions \(0,1\). -/
theorem blockDiagonalPermutation_firstPair :
    blockDiagonalPermutation D₁ R₁ (firstPairSwapFamily a b c ha hb hc) =
      Equiv.swap (0 : Fin 3) 1 := by
  apply Equiv.ext
  intro i
  fin_cases i <;> rfl

/-- The second block-diagonal swap is the adjacent transposition of positions \(1,2\). -/
theorem blockDiagonalPermutation_lastPair :
    blockDiagonalPermutation D₂ R₂ (lastPairSwapFamily a b c ha hb hc) =
      Equiv.swap (1 : Fin 3) 2 := by
  apply Equiv.ext
  intro i
  fin_cases i <;> rfl

/-- Moving the first block across the pair moves it across the two individual factors in order. -/
theorem refinedPermutation_firstPastPair :
    refinedPermutation D₂ R₂ (Equiv.swap (0 : Fin 2) 1) =
      Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 := by
  apply Equiv.ext
  intro i
  fin_cases i <;> rfl

/-- Moving the leading pair past the last block exchanges the last block with its two neighbors. -/
theorem refinedPermutation_pairPastLast :
    refinedPermutation D₁ R₁ (Equiv.swap (0 : Fin 2) 1) =
      Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 := by
  apply Equiv.ext
  intro i
  fin_cases i <;> rfl

/-- The two adjacent swaps moving the first block across the pair have additive lengths. -/
theorem firstPastPair_length_additive :
    (permutationInversions 3 (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1)).card =
      (permutationInversions 3 (Equiv.swap 0 1)).card +
        (permutationInversions 3 (Equiv.swap 1 2)).card := by decide

/-- The two adjacent swaps moving the last block across the leading pair have additive lengths. -/
theorem pairPastLast_length_additive :
    (permutationInversions 3 (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2)).card =
      (permutationInversions 3 (Equiv.swap 1 2)).card +
        (permutationInversions 3 (Equiv.swap 0 1)).card := by decide

end Langlands.Shahidi
