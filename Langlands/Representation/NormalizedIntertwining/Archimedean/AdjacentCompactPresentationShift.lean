import Langlands.Group.GL.AdjacentMerge
import Langlands.Representation.NormalizedIntertwining.Archimedean.Normalized

/-! # Dependence on the adjacent difference in the compact picture -/

namespace Langlands.NormalizedIntertwining.Archimedean

open GeneralLinear Langlands.Archimedean

/-- Two parameters with the same adjacent difference give the same normalized
adjacent operator on the compact picture, with denominators cleared. -/
def AdjacentCompactPresentationShiftStatement : Prop :=
  ∀ {F : Type} [RCLike F] [MeasurableSpace F] {N : ℕ} (B : BlockShape N)
    (l : ℕ) (hl : l + 1 < B.length),
    let σ := B.adjacentSwap l hl
    ∀ (S : ParameterSystem F) (a : Fˣ) (π : Blocks F B)
      (P : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ)),
      IsNormalizedPresentation S a σ π P →
      ∀ (s t : Fin B.length → ℂ),
        s ⟨l, by omega⟩ - s ⟨l + 1, hl⟩ = t ⟨l, by omega⟩ - t ⟨l + 1, hl⟩ →
        ∀ f : inducedKFinite π 0,
          P.den t • P.chartNumerator s (compactRestriction f) =
            P.den s • P.chartNumerator t (compactRestriction f)

end Langlands.NormalizedIntertwining.Archimedean
