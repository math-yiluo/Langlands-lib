import Langlands.Representation.NormalizedIntertwining.SegmentRunArrangement
import Langlands.Representation.NormalizedIntertwining.RefinedLocalImage

/-!
# The Speh blocks of an arrangement

For an arrangement of segment members into items and rational families of the reversal of
every item, the block of an item is the image of the reversal at the real offsets of the item
(`localImage` for the arrangement's refinement). Everything about these blocks (inclusion,
quotient, embedding, the factorization of the block-diagonal reversal) is obtained by
instantiating the general statements of `RefinedLocalImage`; when applying a general statement
whose blocks live in universe `max uF uV`, give its universe levels explicitly (`.{uF, uV}`).
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open _root_.CategoryTheory GeneralLinear Geometric HarmonicAnalysis

universe uF uV

section Blocks

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)
  {m : ℕ} (n k : Fin m → ℕ)
  (π : letI := T.topology; ∀ i, SmoothRep.{0, uF, uV} ℂ (GeneralLinear (n i + 1) F.Carrier))
  {A : List (Fin m × ℕ × ℕ)} (hA : IsArrangement k A)
  (Q : ∀ x : Fin m × ℕ × ℕ, RationalFamily (itemBlocks T n π x)
    (permutedBlocks Fin.revPerm (itemBlocks T n π x)) id (permutedParameter Fin.revPerm))

variable {k} in
/-- The refinement of the reversed items (definitionally the same shapes). -/
abbrev arrTargetRefinement : BlockRefinement (arrShape n hA) :=
  blockDiagonalRefinement (arrShape n hA) (arrRefinement n hA) (fun _ => Fin.revPerm)

/-- The blocks of the reversed items (definitionally the same blocks). -/
abbrev arrTargetBlocks (g : Fin A.length) : Blocks.{uF, uV} T (arrTargetRefinement n hA g) :=
  permutedBlocks Fin.revPerm (arrBlocks T n k π hA g)

/-- The block of every item: the image of its reversal at the real offsets. -/
abbrev arrJ : Blocks.{uF, max uF uV} T (arrShape n hA) :=
  localImage T (arrShape n hA) (arrRefinement n hA) (arrBlocks T n k π hA)
    (fun _ => Fin.revPerm) (arrSourceOffsets n k hA) (fun g => Q A[g])

end Blocks

end Langlands.NormalizedIntertwining
