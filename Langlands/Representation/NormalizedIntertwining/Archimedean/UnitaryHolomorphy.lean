import Langlands.Representation.NormalizedIntertwining.Archimedean.Presentations
import Langlands.Representation.NormalizedIntertwining.Archimedean.Normalized

/-!
# Holomorphy of the archimedean normalized operators for unitary blocks

Mœglin–Waldspurger (1989), Proposition I.10, p. 639, for `F = ℝ` and `F = ℂ`: write each
irreducible unitary `π_j`, after Vogan's classification, as
`J(δ_1, -b_1, b_1)[v_1] × ⋯ × J(δ_k, -b_k, b_k)[v_k]` with discrete series `δ_i`,
half-integers `b_i ≥ 0` and `-1/2 < v_i < 1/2`, and put `e(π_j) = 2 min_i (1/2 - |v_i|)`. If
`Re(s_i - s_j) > -min_h e(π_h)` for all `i < j`, then `N(σ, π, ·)` is holomorphic at `s` and
`N(σ, π, s) ≠ 0`. See the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear

/-- MW Proposition I.10 for the archimedean data `S` of `F`. Let `ε ≤ 1` and let every block
`π_j` be irreducible, admissible and unitarizable, with a presentation
`π_j ≅ J_1[v_1] × ⋯ × J_q[v_q]` (`IsProductPresentation`) in which every `J_l` is
`J(δ_l, -k_l/2, k_l/2)` (`IsSegmentQuotient`) for an irreducible admissible discrete series
`δ_l` of `GL_{d_l}(F)`, and `|v_l| < 1/2` with `ε ≤ 1 - 2|v_l|`; then
`ε ≤ min_h e(π_h)`. If `Re(s_i - s_j) > -ε` for all `i < j`, then `N(σ, π, ·)` for `ψ_a` is
holomorphic at `s` and its value there is nonzero. -/
def UnitaryHolomorphyFor (F : Type) [RCLike F] [MeasurableSpace F] (S : ParameterSystem F) :
    Prop :=
  ∀ (a : Fˣ) (N : ℕ) (B : BlockShape N) (π : Blocks F B),
    (∀ i, (π i).IsIrreducibleAdmissible ∧ S.IsUnitarizable (π i)) →
    ∀ ε : ℝ, ε ≤ 1 →
    (∀ j, ∃ (C : BlockShape (B.size j)) (J : Blocks F C) (v : Fin C.length → ℝ),
      IsProductPresentation (π j) C J v ∧
        ∀ l, |v l| < 1 / 2 ∧ ε ≤ 1 - 2 * |v l| ∧
          ∃ (d k : ℕ) (hd : 0 < d) (h : (k + 1) * d = C.size l) (δ : Block F d) (t : ℝ),
            δ.IsIrreducibleAdmissible ∧ IsDiscreteSeriesBlock S δ t ∧
              IsSegmentQuotient (J l) δ k hd h (-(k : ℝ) / 2)) →
    ∀ (σ : Equiv.Perm (Fin B.length)) (s : Fin B.length → ℂ),
      (∀ i j : Fin B.length, i < j → -ε < (s i - s j).re) →
        IsNormalizedHolomorphicAt S a σ π s ∧
          ∀ A, IsNormalizedValue S a σ π s A → A ≠ 0

/-- MW Proposition I.10 for `GL_N(ℝ)` and for `GL_N(ℂ)`. -/
def UnitaryHolomorphyStatement : Prop :=
  UnitaryHolomorphyFor ℝ realParameterSystem ∧ UnitaryHolomorphyFor ℂ complexParameterSystem

end Langlands.NormalizedIntertwining.Archimedean
