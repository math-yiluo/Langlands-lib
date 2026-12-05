import Langlands.Representation.NormalizedIntertwining.Archimedean.Normalized

/-!
# The cocycle relation of the archimedean normalized intertwining operators

Mœglin–Waldspurger (1989), §I.1 (1), p. 607, for `F = ℝ` and `F = ℂ`:
`N(σ', σπ, σs) ∘ N(σ, π, s) = N(σ'σ, π, s)` as meromorphic families in `s`
(Arthur 1989, Theorem 2.1). See the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear

/-- MW §I.1 (1) for the archimedean data `S` of `F`: for presentations `P₁` of `N(σ, π, ·)`,
`Q` of `N(σ', σπ, ·)` and `P₃` of `N(σ'σ, π, ·)`, all for `ψ_a`,
`Q.num (σs) ∘ P₁.num s / (P₁.den s · Q.den (σs)) = P₃.num s / P₃.den s` with denominators
cleared, for every `s`. -/
def NormalizedCocycleFor (F : Type) [RCLike F] [MeasurableSpace F] (S : ParameterSystem F) :
    Prop :=
  ∀ (a : Fˣ) (N : ℕ) (B : BlockShape N) (π : Blocks F B),
    (∀ i, (π i).IsIrreducibleAdmissible) →
    ∀ (σ σ' : Equiv.Perm (Fin B.length))
      (P₁ : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ))
      (Q : MeromorphicFamily (permutedBlocks σ π)
        (permutedBlocks (B := permutedShape B σ) σ' (permutedBlocks σ π)) id
        (permutedParameter (B := permutedShape B σ) σ'))
      (P₃ : MeromorphicFamily π (permutedBlocks (σ' * σ) π) id (permutedParameter (σ' * σ))),
      IsNormalizedPresentation S a σ π P₁ →
      IsNormalizedPresentation S a (B := permutedShape B σ) σ' (permutedBlocks σ π) Q →
      IsNormalizedPresentation S a (σ' * σ) π P₃ →
      ∀ s : Fin B.length → ℂ,
        P₃.den s • (Q.num (permutedParameter σ s)).1.comp (P₁.num s).1 =
          (P₁.den s * Q.den (permutedParameter σ s)) • (P₃.num s).1

/-- MW §I.1 (1) for `GL_N(ℝ)` and for `GL_N(ℂ)`. -/
def NormalizedCocycleStatement : Prop :=
  NormalizedCocycleFor ℝ realParameterSystem ∧ NormalizedCocycleFor ℂ complexParameterSystem

end Langlands.NormalizedIntertwining.Archimedean
