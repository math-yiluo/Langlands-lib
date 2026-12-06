import Langlands.Representation.NormalizedIntertwining.Archimedean.Normalized

/-!
# The cocycle relation for restricted families of archimedean normalized operators

Mœglin–Waldspurger (1989), §I.1 (1), p. 607, for `F = ℝ` and `F = ℂ`, for the restrictions
of the normalized operators along a continuous parameter map `θ₀ : ℂ^κ → ℂ^m`, as used for
the families in `t` of §I.8, p. 633, and §I.11, pp. 640–641. See the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear

/-- MW §I.1 (1) along a parameter map, for the archimedean data `S` of `F`. Let the blocks
`π_i` be irreducible and admissible and `θ₀ : ℂ^κ → ℂ^m`. For presentations `Q₁` of
`t ↦ N(σ, π, θ₀ t)`, `Q₂` of `t ↦ N(σ', σπ, σ θ₀ t)` and `Q₃` of `t ↦ N(σ'σ, π, θ₀ t)`, each
the restriction (`IsRestrictedPresentation`) of a presentation of the normalized operator for
`ψ_a`, `Q₂.num t ∘ Q₁.num t / (Q₁.den t · Q₂.den t) = Q₃.num t / Q₃.den t` with denominators
cleared, for every `t`. -/
def RestrictedCocycleFor (F : Type) [RCLike F] [MeasurableSpace F] (S : ParameterSystem F) :
    Prop :=
  ∀ (a : Fˣ) (N : ℕ) (B : BlockShape N) (π : Blocks F B),
    (∀ i, (π i).IsIrreducibleAdmissible) →
    ∀ (σ σ' : Equiv.Perm (Fin B.length)) (κ : Type) [Fintype κ]
      (θ₀ : (κ → ℂ) → Fin B.length → ℂ)
      (Q₁ : MeromorphicFamily π (permutedBlocks σ π) (fun t => id (θ₀ t))
        (fun t => permutedParameter σ (θ₀ t)))
      (Q₂ : MeromorphicFamily (permutedBlocks σ π)
        (permutedBlocks (B := permutedShape B σ) σ' (permutedBlocks σ π))
        (fun t => id (permutedParameter σ (θ₀ t)))
        (fun t => permutedParameter (B := permutedShape B σ) σ' (permutedParameter σ (θ₀ t))))
      (Q₃ : MeromorphicFamily π (permutedBlocks (σ' * σ) π) (fun t => id (θ₀ t))
        (fun t => permutedParameter (σ' * σ) (θ₀ t))),
      IsRestrictedPresentation (IsNormalizedPresentation S a σ π) θ₀ Q₁ →
      IsRestrictedPresentation
        (IsNormalizedPresentation S a (B := permutedShape B σ) σ' (permutedBlocks σ π))
        (fun t => permutedParameter σ (θ₀ t)) Q₂ →
      IsRestrictedPresentation (IsNormalizedPresentation S a (σ' * σ) π) θ₀ Q₃ →
      ∀ t : κ → ℂ,
        Q₃.den t • (Q₂.num t).1.comp (Q₁.num t).1 = (Q₁.den t * Q₂.den t) • (Q₃.num t).1

/-- MW §I.1 (1) along a parameter map, for `GL_N(ℝ)` and for `GL_N(ℂ)`. -/
def RestrictedCocycleStatement : Prop :=
  RestrictedCocycleFor ℝ realParameterSystem ∧ RestrictedCocycleFor ℂ complexParameterSystem

end Langlands.NormalizedIntertwining.Archimedean
