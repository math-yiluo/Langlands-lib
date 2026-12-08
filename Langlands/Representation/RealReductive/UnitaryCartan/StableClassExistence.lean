import Langlands.Representation.RealReductive.UnitaryCartan

/-!
# Existence of stable class measures at regular points

For `G = ∏_i U(p_i, n - p_i)` (`productUnitaryGroup ι n p`), a Haar measure `μG` and `c > 0`,
this file states that every regular point `γ` admits `StableClassMeasures μG γ c`: finitely many
representatives of the conjugacy classes of `G` in the stable class of `γ`, with orbit measures
of trace density `c`. It does not prove the statement.
-/

namespace Langlands.RealReductive

open MeasureTheory MeasureTheory.Measure

section Statements

variable (ι : Type*) [Fintype ι] [DecidableEq ι] (n : ℕ) (p : ι → ℕ)

/-- **Stable class measures exist at regular points.** For every Haar measure `μG` on
`∏_i U(p_i, n - p_i)`, every `c > 0` and every regular point `γ`, there are finitely many
pairwise non-conjugate representatives of the conjugacy classes in the stable class of `γ`,
with Haar measures of trace density `c` on their centralizers and compatible measures on the
quotients. -/
def UnitaryRegularStableClassMeasuresStatement : Prop :=
  ∀ (μG : Measure (productUnitaryGroup ι n p)) [IsHaarMeasure μG] (c : ℝ), 0 < c →
    ∀ γ, IsRegularPoint ι n p γ → Nonempty (StableClassMeasures ι n p μG γ c)

end Statements

end Langlands.RealReductive
