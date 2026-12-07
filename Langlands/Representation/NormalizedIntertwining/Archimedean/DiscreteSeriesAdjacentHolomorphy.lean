import Langlands.Representation.NormalizedIntertwining.Archimedean.Normalized

/-!
# Holomorphy of the archimedean normalized operator exchanging two adjacent discrete series

Mœglin–Waldspurger (1989), Lemma I.7, p. 624, with Lemma I.5 (ii), p. 613, for `F = ℝ` and
`F = ℂ` and the transposition `σ` of two adjacent blocks: if the blocks are irreducible
admissible discrete series (MW §I.3) and `|Re(s_k - s_{k+1})| < 1`, then the two twisted
discrete series are not linked, their product is irreducible, and `N(σ, δ, ·)` is holomorphic
at `s`. See the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear

/-- MW Lemmas I.7 and I.5 (ii) for an adjacent transposition and the archimedean data `S` of
`F`: for irreducible admissible discrete series blocks `δ_l`, adjacent indices `i`,
`j = i + 1` and `-1 < Re(s_i - s_j) < 1`, the normalized operator `N((i j), δ, ·)` for `ψ_a`
is holomorphic at `s`. -/
def DiscreteSeriesAdjacentHolomorphyFor (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) : Prop :=
  ∀ (a : Fˣ) (N : ℕ) (B : BlockShape N) (δ : Blocks F B),
    (∀ l, (δ l).IsIrreducibleAdmissible ∧ ∃ t : ℝ, IsDiscreteSeriesBlock S (δ l) t) →
    ∀ (i j : Fin B.length), j.val = i.val + 1 →
    ∀ s : Fin B.length → ℂ, -1 < (s i - s j).re → (s i - s j).re < 1 →
      IsNormalizedHolomorphicAt S a (Equiv.swap i j) δ s

/-- MW Lemmas I.7 and I.5 (ii) for adjacent transpositions of discrete series, for `GL_N(ℝ)`
and for `GL_N(ℂ)`. -/
def DiscreteSeriesAdjacentHolomorphyStatement : Prop :=
  DiscreteSeriesAdjacentHolomorphyFor ℝ realParameterSystem ∧
    DiscreteSeriesAdjacentHolomorphyFor ℂ complexParameterSystem

end Langlands.NormalizedIntertwining.Archimedean
