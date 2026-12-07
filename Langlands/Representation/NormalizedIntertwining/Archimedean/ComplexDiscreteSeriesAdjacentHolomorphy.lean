import Langlands.Representation.NormalizedIntertwining.Archimedean.Normalized

/-!
# Adjacent exchange of complex discrete series above `-1`

In the complex case the rank-one integral and the normalization of Mœglin–Waldspurger,
§I.1, give regularity on the half-plane `Re(s_i - s_j) > -1` for the exchange of adjacent
discrete series. See the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear

/-- The exchange of adjacent complex discrete series is regular wherever
`-1 < Re(s_i - s_j)`. -/
def ComplexDiscreteSeriesAdjacentHolomorphyStatement : Prop :=
  ∀ (a : ℂˣ) (N : ℕ) (B : BlockShape N) (δ : Blocks ℂ B),
    (∀ l, (δ l).IsIrreducibleAdmissible ∧
      ∃ t : ℝ, IsDiscreteSeriesBlock complexParameterSystem (δ l) t) →
    ∀ (i j : Fin B.length), j.val = i.val + 1 →
    ∀ s : Fin B.length → ℂ, -1 < (s i - s j).re →
      IsNormalizedHolomorphicAt complexParameterSystem a (Equiv.swap i j) δ s

end Langlands.NormalizedIntertwining.Archimedean
