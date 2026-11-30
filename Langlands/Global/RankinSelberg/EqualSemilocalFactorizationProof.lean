import Langlands.Global.RankinSelberg.EqualSemilocalFactorizationReduction
import Langlands.Global.RankinSelberg.ComplexPlaceFunctionalEquationProof
import Langlands.Global.RankinSelberg.RealPlaceFunctionalEquationProof
import Langlands.Global.RankinSelberg.ArchimedeanFactorizationProof
import Langlands.Global.RankinSelberg.ArchimedeanCentralSignProof

/-!
# The factorization and archimedean premise of the equal-rank semi-local functional equation

A proof of `Langlands.Global.RankinSelbergGlobal.EqualSemilocalFactorizationStatement`, the
premise of the equal-rank semi-local reduction `equalSemilocalReduction`: the Library's
reduction `equalSemilocalFactorizationReduction` applied to the equal-rank archimedean
functional equations at the complex places (`complexPlaceFunctionalEquation`) and at the real
places (`realPlaceFunctionalEquation`) (Jacquet 2009, Theorem 2.1), the equal-rank
factorization over `S` and the infinite places (`archimedeanFactorization`; Cogdell 2004,
pp.219–220) and the central sign (`archimedeanCentralSign`; Cogdell 2004, p.220). See the
paired Markdown.
-/

universe u uQ

set_option autoImplicit false

namespace Langlands.Global.RankinSelbergGlobal

/-- **The factorization and archimedean premise of the equal-rank semi-local functional
equation** (Cogdell 2004, proof of Theorem 4.1, pp.219–220; Jacquet 2009, Theorem 2.1): for
suitable pure tensors spherical and standard outside `S`, the partial equal-rank integrals over
`S` and the infinite places factor as an archimedean part times the local integrals at the
places of `S`, the archimedean parts satisfy the product of the archimedean functional
equations, and the signs cancel by the triviality of the central character on `F^×`. -/
theorem equalSemilocalFactorization : EqualSemilocalFactorizationStatement.{u, uQ} :=
  equalSemilocalFactorizationReduction complexPlaceFunctionalEquation.2
    realPlaceFunctionalEquation.2 archimedeanFactorization.2 archimedeanCentralSign

end Langlands.Global.RankinSelbergGlobal
