import Langlands.Representation.NormalizedIntertwining.Archimedean.Normalized

/-!
# Holomorphy of the archimedean normalized intertwining operators for tempered blocks

Mœglin–Waldspurger (1989), §I.1 (2), p. 607, for `F = ℝ` and `F = ℂ`: for tempered blocks and
`Re(s_i - s_j) ≥ 0` on `inv(σ)`, `N(σ, π, ·)` is holomorphic and nonzero at `s`. See the
paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear

/-- MW §I.1 (2) for the archimedean data `S` of `F`: for irreducible admissible tempered
blocks and `Re(s_i - s_j) ≥ 0` on `inv(σ)`, `N(σ, π, ·)` for `ψ_a` is holomorphic at `s` and
its value there is nonzero. -/
def TemperedHolomorphyFor (F : Type) [RCLike F] [MeasurableSpace F] (S : ParameterSystem F) :
    Prop :=
  ∀ (a : Fˣ) (N : ℕ) (B : BlockShape N) (π : Blocks F B),
    (∀ i, (π i).IsIrreducibleAdmissible ∧ IsTemperedBlock S (π i)) →
    ∀ (σ : Equiv.Perm (Fin B.length)) (s : Fin B.length → ℂ),
      (∀ ij ∈ permutationInversions B.length σ, 0 ≤ (s ij.1 - s ij.2).re) →
        IsNormalizedHolomorphicAt S a σ π s ∧
          ∀ A, IsNormalizedValue S a σ π s A → A ≠ 0

/-- MW §I.1 (2) for `GL_N(ℝ)` and for `GL_N(ℂ)`. -/
def TemperedHolomorphyStatement : Prop :=
  TemperedHolomorphyFor ℝ realParameterSystem ∧ TemperedHolomorphyFor ℂ complexParameterSystem

end Langlands.NormalizedIntertwining.Archimedean
