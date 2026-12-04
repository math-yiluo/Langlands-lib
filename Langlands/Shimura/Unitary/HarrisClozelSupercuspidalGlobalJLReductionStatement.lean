import Langlands.Shimura.Unitary.HarrisClozelSupercuspidalGlobalJLStatement
import Langlands.TraceFormula.GroupSchemeL2RestrictedTraceFactorizationStatement
import Langlands.Automorphic.DivisionAlgebraHeckeClassFinitenessStatement
import Langlands.JacquetLanglands.Statements

/-!
# Global Jacquet–Langlands for the Harris division algebra, from three inputs

The proposition `HarrisClozelSupercuspidalGlobalJLReductionStatement` asserts that
`HarrisClozelSupercuspidalGlobalJLStatement` follows from three results:

* `GroupSchemeL2RestrictedTraceFactorizationStatement`: a closed irreducible invariant subspace
  `P` of the canonical `L²` of a connected reductive group over a number field has irreducible
  admissible local factors at all finite places and an archimedean factor. At the finite places
  where the local factor has a one-dimensional space of vectors fixed by a given compact open
  subgroup, the corresponding Hecke algebra acts on these vectors by a character. There is a
  constant `c > 0` with the following property. Let `f` be a restricted tensor product test
  function unramified outside a finite set of finite places containing a fixed finite set. If
  `f` is integrable, and if the archimedean integrated operator and the compression to `P` of
  the integrated action of `f` are trace class, then the trace of that compression is `c` times
  the archimedean trace times the product of the local characters;
* `DivisionAlgebraHeckeClassFinitenessStatement`: let `A` be a central division algebra of
  dimension `n²` over a number field and let `Ω` be a finite set of finite places at which the
  completions of `A` are division or matrix algebras, with matrix charts outside `Ω` and at
  infinity. In a fixed Hilbert-sum decomposition of the canonical `L²` of the unit group of `A`
  into closed irreducible invariant subspaces, only finitely many members have the spherical
  Hecke characters of a given cuspidal representation of `GL_n`, trivial on the split centre,
  at every finite place outside `Ω` and an archimedean constituent in common with it;
* `JacquetLanglandsCharZeroStatement`: the local Jacquet–Langlands correspondence over a
  nonarchimedean local field of characteristic zero.

The module contains no proof. See the paired Markdown.
-/

namespace Langlands.Shimura.HarrisClozel

open Langlands.Automorphic Langlands.Automorphic.DivisionHeckeClass
open Langlands.JacquetLanglands Langlands.TraceFormula

/-- **Global Jacquet–Langlands for the Harris division algebra from restricted trace
factorization, finiteness of Hecke classes and the local correspondence.** The factorization
of restricted traces on irreducible summands of the canonical `L²`, the finiteness of the
members of a Hilbert-sum decomposition of the canonical `L²` of the division group in a Hecke
class and the local Jacquet–Langlands correspondence imply the existence of the global
transfer for cuspidal representations that are square-integrable and supercuspidal at the two
division places. -/
def HarrisClozelSupercuspidalGlobalJLReductionStatement : Prop :=
  GroupSchemeL2RestrictedTraceFactorizationStatement →
    DivisionAlgebraHeckeClassFinitenessStatement →
      JacquetLanglandsCharZeroStatement.{0, 0, 0} →
        HarrisClozelSupercuspidalGlobalJLStatement

end Langlands.Shimura.HarrisClozel
