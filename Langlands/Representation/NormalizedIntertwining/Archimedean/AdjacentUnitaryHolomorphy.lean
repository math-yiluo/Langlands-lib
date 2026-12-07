import Langlands.Representation.NormalizedIntertwining.Archimedean.Normalized

/-!
# Holomorphy of the archimedean normalized operators of adjacent transpositions on the unitary axis

Mœglin–Waldspurger (1989), §I.1 (3), first assertion, for `F = ℝ` and `F = ℂ` and the
transposition `σ` of two adjacent blocks (for archimedean fields MW cite Arthur 1989,
Theorem 2.1): if every `π_i` is unitarizable and `Re(s_k - s_{k+1}) = 0`, then `N(σ, π, ·)` is
holomorphic at `s`. See the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear

/-- MW §I.1 (3), holomorphy, for an adjacent transposition and the archimedean data `S` of
`F`: for irreducible admissible unitarizable blocks, adjacent indices `i`, `j = i + 1` and
`Re(s_i - s_j) = 0`, the normalized operator `N((i j), π, ·)` for `ψ_a` is holomorphic at
`s`. -/
def AdjacentUnitaryHolomorphyFor (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) : Prop :=
  ∀ (a : Fˣ) (N : ℕ) (B : BlockShape N) (π : Blocks F B),
    (∀ i, (π i).IsIrreducibleAdmissible ∧ S.IsUnitarizable (π i)) →
    ∀ (i j : Fin B.length), j.val = i.val + 1 →
    ∀ s : Fin B.length → ℂ, (s i - s j).re = 0 →
      IsNormalizedHolomorphicAt S a (Equiv.swap i j) π s

/-- MW §I.1 (3), holomorphy, for adjacent transpositions, for `GL_N(ℝ)` and for `GL_N(ℂ)`. -/
def AdjacentUnitaryHolomorphyStatement : Prop :=
  AdjacentUnitaryHolomorphyFor ℝ realParameterSystem ∧
    AdjacentUnitaryHolomorphyFor ℂ complexParameterSystem

end Langlands.NormalizedIntertwining.Archimedean
