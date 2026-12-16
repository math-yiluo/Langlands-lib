import Langlands.Endoscopy.Real.RealDiscreteDiscriminantStatement
import Langlands.Endoscopy.Real.RealOddBlocksProof

/-! # The discriminant sign from real orthogonal blocks -/

namespace Langlands.Endoscopy.Real

open Weil.Archimedean RealWeil Finset

/-- In dimension `2 * (m + 1)`, exactly `m + 1` blocks contribute a negative
sign to the determinant of the standard lift `j`. -/
theorem realDiscreteDiscriminant : RealDiscreteDiscriminantStatement := by
  intro m t χ φ D
  apply Units.ext
  apply Int.cast_injective (α := ℂ)
  rw [D.det_product j, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
    Int.cast_pow, Int.cast_neg, Int.cast_one]
  let f (i : Fin t) := LinearMap.det (columnRep (D.block i) j)
  have plane (i : Fin t) (hi : D.dim i = 2) : f i = -1 :=
    det_j_plane (D.irreducible i) (D.parity i) hi
  have product (s : Finset (Fin t)) (hs : ∀ i ∈ s, f i = -1) :
      ∏ i ∈ s, f i = (-1 : ℂ) ^ s.card := by
    calc
      _ = ∏ _i ∈ s, (-1 : ℂ) := prod_congr rfl hs
      _ = _ := prod_const _
  change ∏ i, f i = (-1 : ℂ) ^ (m + 1)
  by_cases h : ∃ i, Odd (D.dim i)
  · obtain ⟨p, q, _, hp, hq, rest, hcard⟩ := (realOddBlocks D).1.mp h
    have hrest (i : Fin t) (hi : i ∈ univ.erase p) : f i = -1 := by
      by_cases hiq : i = q
      · subst i
        exact hq.det_j
      · exact plane i (rest i (mem_erase.mp hi).1 hiq)
    have htriv : f p = 1 := hp.det_j
    rw [← mul_prod_erase _ f (mem_univ p), htriv, one_mul, product _ hrest,
      card_erase_of_mem (mem_univ p), card_univ, hcard, Nat.add_sub_assoc (by decide : 1 ≤ 2)]
  · obtain ⟨hall, hcard⟩ := (realOddBlocks D).2.mp h
    rw [product univ (fun i _ => plane i (hall i)), card_univ, hcard]

end Langlands.Endoscopy.Real
