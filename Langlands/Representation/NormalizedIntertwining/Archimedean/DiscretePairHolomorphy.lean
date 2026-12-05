import Langlands.Representation.NormalizedIntertwining.Archimedean.Normalized

/-!
# Holomorphy of the archimedean normalized operator for a pair of discrete series

Mœglin–Waldspurger (1989), Lemma I.4 (ii), p. 611: for archimedean `F` and discrete series
`δ`, `δ'` with parameters `t`, `t'` (MW §I.3, pp. 610–611), the normalized operator
`N(σ, δ ⊗ δ', ·)` is holomorphic at `(s, s')` when `Re(s - s') - (t + t') ∉ ℤ`. See the
paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear

/-- MW Lemma I.4 (ii) for the archimedean data `S` of `F`: for a shape with two blocks,
irreducible admissible discrete series blocks `δ_i` with parameters `t_i`, and `s` with
`Re(s_0 - s_1) - (t_0 + t_1) ∉ ℤ`, `N(σ, δ, ·)` for `ψ_a` is holomorphic at `s` for every
`σ ∈ S_2`. -/
def DiscretePairHolomorphyFor (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) : Prop :=
  ∀ (a : Fˣ) (N : ℕ) (B : BlockShape N), B.length = 2 →
    ∀ (δ : Blocks F B) (t : Fin B.length → ℝ),
      (∀ i, (δ i).IsIrreducibleAdmissible ∧ IsDiscreteSeriesBlock S (δ i) (t i)) →
      ∀ (σ : Equiv.Perm (Fin B.length)) (s : Fin B.length → ℂ),
        (∀ i j : Fin B.length, i < j → ∀ z : ℤ, (s i - s j).re - (t i + t j) ≠ z) →
          IsNormalizedHolomorphicAt S a σ δ s

/-- MW Lemma I.4 (ii) for `GL_N(ℝ)` and for `GL_N(ℂ)`. -/
def DiscretePairHolomorphyStatement : Prop :=
  DiscretePairHolomorphyFor ℝ realParameterSystem ∧
    DiscretePairHolomorphyFor ℂ complexParameterSystem

end Langlands.NormalizedIntertwining.Archimedean
