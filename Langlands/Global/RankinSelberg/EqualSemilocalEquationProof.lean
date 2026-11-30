import Langlands.Global.RankinSelberg.EqualSemilocalReduction
import Langlands.Global.RankinSelberg.EqualSemilocalFactorizationProof

/-! # Semi-local functional equation of the equal-rank partial Whittaker integrals

A proof of `Langlands.Global.RankinSelbergGlobal.EqualSemilocalEquationStatement`
(Cogdell 2004, proof of Theorem 4.1, pp.219–220, with Theorem 3.2, p.214, and §3.2,
pp.216–217): the conditional reduction `equalSemilocalReduction` applied to the proved
factorization and archimedean premise `equalSemilocalFactorization`. See the paired Markdown.
-/

universe u uQ

set_option autoImplicit false

namespace Langlands.Global.RankinSelbergGlobal

/-- **Cogdell 2004, proof of Theorem 4.1, pp.219–220, with Theorem 3.2, p.214, and §3.2,
pp.216–217**: the semi-local functional equation of the equal-rank partial Whittaker
integrals over the exceptional finite places and the infinite places. -/
theorem equalSemilocalEquation : EqualSemilocalEquationStatement.{u, uQ} :=
  equalSemilocalReduction equalSemilocalFactorization

end Langlands.Global.RankinSelbergGlobal
