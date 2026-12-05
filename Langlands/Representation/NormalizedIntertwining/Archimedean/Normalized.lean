import Langlands.Representation.NormalizedIntertwining.Archimedean.NormalizingFactor

/-!
# Normalized local intertwining operators of `GL_N(ℝ)` and `GL_N(ℂ)`

Mœglin–Waldspurger (1989), §I.1, p. 607: `N(σ, π, s) = r(σ, π, s)⁻¹ M(σ, π, s)`, with the
unnormalized operator `M` taken for the Haar measure on `F` that is self-dual for `ψ`, and
`r` the Rankin–Selberg normalizing factor of the Langlands parameters. A meromorphic family
presents `N` when it is `r⁻¹ M` after clearing all denominators. See the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear

variable {F : Type} [RCLike F] [MeasurableSpace F] (S : ParameterSystem F)
  {N : ℕ} {B : BlockShape N}

/-- `P` presents MW's normalized operator `N(σ, π, ·) = r(σ, π, ·)⁻¹ M(σ, π, ·)` for the
additive character `ψ_a`: for Langlands parameters `ds` of the blocks and a presentation `P₀`
of `M(σ, π, ·)` for the Haar measure self-dual for `ψ_a`, `P.num s / P.den s` is
`(normalizingDenominator / normalizingNumerator) · P₀.num s / P₀.den s` with all
denominators cleared, for every `s`. -/
def IsNormalizedPresentation (a : Fˣ) (σ : Equiv.Perm (Fin B.length)) (π : Blocks F B)
    (P : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ)) : Prop :=
  ∃ (ds : Fin B.length → List S.Param)
    (P₀ : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ)),
    IsBlockParameters S π ds ∧
      IsUnnormalizedPresentation (S.selfDualMeasure a) σ π P₀ ∧
      ∀ s : Fin B.length → ℂ,
        (normalizingNumerator S σ ds s * P₀.den s) • P.num s =
          (P.den s * normalizingDenominator S σ ds a s) • P₀.num s

/-- `N(σ, π, ·)` for `ψ_a` is holomorphic at `s`. -/
def IsNormalizedHolomorphicAt (a : Fˣ) (σ : Equiv.Perm (Fin B.length)) (π : Blocks F B)
    (s : Fin B.length → ℂ) : Prop :=
  IsHolomorphicAt (IsNormalizedPresentation S a σ π) s

/-- `A` is the value `N(σ, π, s) : I(π, s) → I(σπ, σs)` for `ψ_a` at a point `s` of
holomorphy. -/
def IsNormalizedValue (a : Fˣ) (σ : Equiv.Perm (Fin B.length)) (π : Blocks F B)
    (s : Fin B.length → ℂ)
    (A : InducedMap π s (permutedBlocks σ π) (permutedParameter σ s)) : Prop :=
  IsValueAt (IsNormalizedPresentation S a σ π) s A

end Langlands.NormalizedIntertwining.Archimedean
