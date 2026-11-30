import Langlands.Global.RankinSelberg.UnequalSemilocalArchimedeanReduction
import Langlands.Global.RankinSelberg.ComplexPlaceFunctionalEquationProof
import Langlands.Global.RankinSelberg.RealPlaceFunctionalEquationProof
import Langlands.Global.RankinSelberg.ArchimedeanFactorizationProof
import Langlands.Global.RankinSelberg.ArchimedeanCentralSignProof

/-! # Semi-local functional equation of the unequal-rank partial Whittaker integrals

A proof of `Langlands.Global.RankinSelbergGlobal.UnequalSemilocalEquationStatement`
(Cogdell 2004, proof of Theorem 4.1, pp.219–220, with Theorem 3.2, p.214, and §3.2,
pp.216–217): the conditional reduction `unequalSemilocalArchimedeanReduction` applied to the
archimedean semi-local theory `ArchimedeanSemilocalTheoryStatement`, whose three parts are the
proved theorems `complexPlaceFunctionalEquation`, `realPlaceFunctionalEquation`,
`archimedeanFactorization` and `archimedeanCentralSign`. See the paired Markdown.
-/

universe u uQ

set_option autoImplicit false

namespace Langlands.Global.RankinSelbergGlobal

/-- **The archimedean semi-local theory, both ranks**: the archimedean functional equations at
the complex and the real places, the factorization of the partial integrals over `S` and the
infinite places, and the central sign. -/
theorem archimedeanSemilocalTheory : ArchimedeanSemilocalTheoryStatement.{u, uQ} :=
  ⟨⟨complexPlaceFunctionalEquation, realPlaceFunctionalEquation⟩, archimedeanFactorization,
    archimedeanCentralSign⟩

/-- **Cogdell 2004, proof of Theorem 4.1, pp.219–220, with Theorem 3.2, p.214, and §3.2,
pp.216–217**: the semi-local functional equation of the unequal-rank partial Whittaker
integrals over the exceptional finite places and the infinite places. -/
theorem unequalSemilocalEquation : UnequalSemilocalEquationStatement.{u, uQ} :=
  unequalSemilocalArchimedeanReduction archimedeanSemilocalTheory

end Langlands.Global.RankinSelbergGlobal
