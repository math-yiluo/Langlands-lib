import Langlands.Representation.NormalizedIntertwining.Archimedean.Normalized

/-!
# Holomorphy of the archimedean normalized operators at unitary inversion differences

Mœglin–Waldspurger (1989), §I.1 (3), first assertion, p. 607, for `F = ℝ` and `F = ℂ`: for
unitarizable blocks and `Re(s_i - s_j) = 0` on `inv(σ)`, `N(σ, π, ·)` is holomorphic at `s`.
See the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear

/-- The first assertion of MW §I.1 (3) for the archimedean data `S` of `F`: for irreducible
admissible unitarizable blocks and `Re(s_i - s_j) = 0` on `inv(σ)`, `N(σ, π, ·)` for `ψ_a` is
holomorphic at `s`. -/
def UnitaryInversionHolomorphyFor (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) : Prop :=
  ∀ (a : Fˣ) (N : ℕ) (B : BlockShape N) (π : Blocks F B),
    (∀ i, (π i).IsIrreducibleAdmissible ∧ S.IsUnitarizable (π i)) →
    ∀ (σ : Equiv.Perm (Fin B.length)) (s : Fin B.length → ℂ),
      (∀ ij ∈ permutationInversions B.length σ, (s ij.1 - s ij.2).re = 0) →
        IsNormalizedHolomorphicAt S a σ π s

/-- The first assertion of MW §I.1 (3) for `GL_N(ℝ)` and for `GL_N(ℂ)`. -/
def UnitaryInversionHolomorphyStatement : Prop :=
  UnitaryInversionHolomorphyFor ℝ realParameterSystem ∧
    UnitaryInversionHolomorphyFor ℂ complexParameterSystem

end Langlands.NormalizedIntertwining.Archimedean
