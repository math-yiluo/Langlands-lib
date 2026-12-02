import Langlands.Global.AdelicParabolicSliceAutomorphyStatement
import Langlands.Global.AdelicIwasawaFiniteSmoothnessStatement

/-! # The slice criterion for automorphy, from smoothness along an Iwasawa subgroup

The implication from `IwasawaFiniteSmoothnessStatement` (a continuous, finite-level,
`K_∞`-finite function on `G(𝔸)` that is smooth along `P(𝔸_∞)` after every right translation by
`K` is smooth) to `ParabolicSliceAutomorphyCriterionStatement` (Mœglin–Waldspurger I.2.17, "if"
direction, with smoothness replaced by continuity and finite level). -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Global

/-- Smoothness of `K_∞`-finite functions that are smooth along an Iwasawa subgroup implies the
slice criterion for automorphy on `U_J(𝔸) M_J(F) \ G(𝔸)` (Mœglin–Waldspurger I.2.17, "if"
direction). -/
def ParabolicSliceAutomorphyCriterionReductionStatement : Prop :=
  IwasawaFiniteSmoothnessStatement.{0} → ParabolicSliceAutomorphyCriterionStatement

end Langlands.Global
