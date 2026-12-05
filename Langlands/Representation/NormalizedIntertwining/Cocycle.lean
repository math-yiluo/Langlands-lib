import Langlands.Representation.NormalizedIntertwining.Normalized

/-!
# The cocycle relation of the normalized intertwining operators

Mœglin–Waldspurger (1989), §I.1 (1), p. 607:
`N(σ', σπ, σs) ∘ N(σ, π, s) = N(σ'σ, π, s)` as meromorphic families in `s`
(Shahidi 1983, Theorem 3.1). See the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis

universe uF uV

/-- MW §I.1 (1): for presentations `P₁` of `N(σ, π, ·)`, `Q` of `N(σ', σπ, ·)` and `P₃` of
`N(σ'σ, π, ·)`, `Q.num (σs) ∘ P₁.num s / (P₁.den(χ_s) Q.den(χ_{σs})) =
P₃.num s / P₃.den(χ_s)` with denominators cleared, for every `s`. -/
def NormalizedCocycleStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{uF} p)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    (N : ℕ) (B : BlockShape N) (π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B),
    (∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible) →
    ∀ (σ σ' : Equiv.Perm (Fin B.length))
      (P₁ : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ))
      (Q : RationalFamily (permutedBlocks σ π)
        (permutedBlocks (B := permutedShape B σ) σ' (permutedBlocks σ π)) id
        (permutedParameter (B := permutedShape B σ) σ'))
      (P₃ : RationalFamily π (permutedBlocks (σ' * σ) π) id (permutedParameter (σ' * σ))),
      IsNormalizedPresentation F ψ ν σ π P₁ →
      IsNormalizedPresentation F ψ ν (B := permutedShape B σ) σ' (permutedBlocks σ π) Q →
      IsNormalizedPresentation F ψ ν (σ' * σ) π P₃ →
      ∀ s : Fin B.length → ℂ,
        P₃.denAt s • (Q.num (permutedParameter σ s)).comp (P₁.num s) =
          (P₁.denAt s * Q.denAt (permutedParameter σ s)) • P₃.num s

end Langlands.NormalizedIntertwining
