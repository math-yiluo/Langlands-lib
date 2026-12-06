import Langlands.Representation.NormalizedIntertwining.Archimedean.Presentations
import Langlands.Representation.NormalizedIntertwining.Archimedean.Normalized

/-!
# Holomorphy of the archimedean normalized operators for Speh blocks

Mœglin–Waldspurger (1989), Proposition I.10, p. 639, for `F = ℝ` and `F = ℂ`, in the case in
which every block is a Speh representation `J(δ, -b, b)` with a discrete series `δ`. Then
`e(J_k) = 1`, and if `Re(t_k - t_l) > -1` for all `k < l`, the normalized operator
`N(σ, J, ·)` is holomorphic at `t` and its values there are nonzero. See the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear

/-- MW Proposition I.10 for Speh blocks (`ε = 1`), for the archimedean data `S` of `F`. Let
every block `J_k` be `J(δ_k, -c_k/2, c_k/2)` (`IsSegmentQuotient (J k) δ c hd h (-c/2)`) for
an irreducible admissible discrete series `δ_k` of `GL_{d_k}(F)` in the sense of MW §I.3
(`IsDiscreteSeriesBlock S δ t` for some `t`) and some `c_k ≥ 0`. If `Re(t_k - t_l) > -1` for
all `k < l`, then for every `σ` the operator `N(σ, J, ·)` for `ψ_a` is holomorphic at `t`
and its values there are nonzero. -/
def SpehBlockHolomorphyFor (F : Type) [RCLike F] [MeasurableSpace F] (S : ParameterSystem F) :
    Prop :=
  ∀ (a : Fˣ) (N : ℕ) (B : BlockShape N) (J : Blocks F B),
    (∀ k, ∃ (d c : ℕ) (hd : 0 < d) (h : (c + 1) * d = B.size k) (δ : Block F d) (t : ℝ),
      δ.IsIrreducibleAdmissible ∧ IsDiscreteSeriesBlock S δ t ∧
        IsSegmentQuotient (J k) δ c hd h (-(c : ℝ) / 2)) →
    ∀ t : Fin B.length → ℂ, (∀ k l : Fin B.length, k < l → -1 < (t k - t l).re) →
    ∀ σ : Equiv.Perm (Fin B.length),
      IsNormalizedHolomorphicAt S a σ J t ∧
        ∀ A, IsNormalizedValue S a σ J t A → A ≠ 0

/-- MW Proposition I.10 for Speh blocks, for `GL_N(ℝ)` and for `GL_N(ℂ)`. -/
def SpehBlockHolomorphyStatement : Prop :=
  SpehBlockHolomorphyFor ℝ realParameterSystem ∧ SpehBlockHolomorphyFor ℂ complexParameterSystem

end Langlands.NormalizedIntertwining.Archimedean
