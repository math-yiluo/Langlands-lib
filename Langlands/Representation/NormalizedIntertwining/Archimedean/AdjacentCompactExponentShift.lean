import Langlands.Group.GL.AdjacentMerge
import Langlands.Representation.NormalizedIntertwining.Archimedean.CompactWeights

/-! # An exponent shift for an adjacent archimedean intertwining integral -/

namespace Langlands.NormalizedIntertwining.Archimedean

open GeneralLinear

/-- For a shift equal on the two exchanged slots, the source multiplier at the
translated argument agrees with the permuted target multiplier. -/
def AdjacentCompactExponentShiftStatement : Prop :=
  ∀ {F : Type} [RCLike F] {N : ℕ} (B : BlockShape N) (l : ℕ) (hl : l + 1 < B.length)
    (d : Fin B.length → ℂ), d ⟨l, by omega⟩ = d ⟨l + 1, hl⟩ →
    ∀ (x : InversionCoordinates B (B.adjacentSwap l hl) → F) (g : Langlands.GeneralLinear N F),
      exponentWeight B d
        ((weylRepresentative F B (B.adjacentSwap l hl))⁻¹ *
          inversionRadical F B (B.adjacentSwap l hl) x * g) =
        exponentWeight (permutedShape B (B.adjacentSwap l hl))
          (permutedParameter (B.adjacentSwap l hl) d) g

end Langlands.NormalizedIntertwining.Archimedean
