import Langlands.Group.GL.AdjacentMerge
import Langlands.Representation.NormalizedIntertwining.Archimedean.CompactWeights

/-! # Equal adjacent differences for convergent archimedean intertwining integrals -/

namespace Langlands.NormalizedIntertwining.Archimedean

open GeneralLinear HarmonicAnalysis

/-- In the domain of convergence, an adjacent intertwining integral commutes
with change of exponents that preserves the adjacent difference. -/
def AdjacentCompactIntegralShiftStatement : Prop :=
  ∀ {F : Type} [RCLike F] [MeasurableSpace F] {N : ℕ} (B : BlockShape N)
    (l : ℕ) (hl : l + 1 < B.length),
    let σ := B.adjacentSwap l hl
    ∀ (μ : AdditiveHaarMeasure F) (π : Blocks F B) (s t : Fin B.length → ℂ),
      s ⟨l, by omega⟩ - s ⟨l + 1, hl⟩ = t ⟨l, by omega⟩ - t ⟨l + 1, hl⟩ →
      ∀ (Aₛ : InducedMap π s (permutedBlocks σ π) (permutedParameter σ s))
        (Aₜ : InducedMap π t (permutedBlocks σ π) (permutedParameter σ t)),
        IsIntertwiningIntegral μ σ π s Aₛ → IsIntertwiningIntegral μ σ π t Aₜ →
        ∀ f : inducedKFinite π s,
          Aₜ.val (changeExponents B π s t f) =
            changeExponents (permutedShape B σ) (permutedBlocks σ π)
              (permutedParameter σ s) (permutedParameter σ t) (Aₛ.val f)

end Langlands.NormalizedIntertwining.Archimedean
