import Langlands.JacquetLanglands.TransferInputs.DivisionTwoPlaceIdentity
import Langlands.TraceFormula.DivisionAlgebraCuspidalProductTraceComparisonStatement
import Langlands.TraceFormula.GeneralLinearCuspidalTestSpectralExpansionStatement
import Langlands.TraceFormula.GroupSchemeL2ExactRestrictedTraceFactorizationStatement
import Langlands.Automorphic.DivisionAlgebraRelativeHeckeClassFinitenessStatement
import Langlands.Automorphic.GeneralLinearCanonicalCuspidalLocalGenericityStatement

/-!
# The two-place character identity from the global comparison, as an implication

`DivisionTwoPlaceIdentityReductionStatement` states that the two-place character identity of
Deligne–Kazhdan–Vignéras (§B.1) follows from five global statements: the cuspidal trace
comparison of a division algebra with `GL_n`, the spectral expansion and strong multiplicity
one for `L²([GL_n])`, the exact restricted tensor product trace factorization, the finiteness
of relative Hecke classes of division algebras, and the local genericity of the cuspidal
summands of `L²([GL_n])`. The module states the implication and does not prove it. See the
paired Markdown.
-/

namespace Langlands.JacquetLanglands

universe u uV uW

/-- **The two-place character identity from the global comparison** (Deligne–Kazhdan–Vignéras,
§B.1.a–e), as an implication. Assume

* the cuspidal trace comparison between `GL_n` and the units of a central division algebra
  over a number field ramified at two finite places
  (`TraceFormula.DivisionAlgebraCuspidalProductTraceComparisonStatement`);
* the spectral expansion of `tr R(f)` on `L²([GL_n])` for a test function `f` cuspidal at one
  place, with strong multiplicity one for its terms
  (`TraceFormula.GeneralLinearCuspidalTestSpectralExpansionStatement`);
* the restricted tensor product trace factorization of the irreducible summands of `L²([G])`
  with the exact Haar constant
  (`TraceFormula.GroupSchemeL2ExactRestrictedTraceFactorizationStatement`);
* the finiteness of the Hecke class of an irreducible summand of `L²([Aˣ])`
  (`Automorphic.DivisionHeckeClass.DivisionAlgebraRelativeHeckeClassFinitenessStatement`);
* the local genericity of the irreducible summands of the cuspidal `L²([GL_n])`
  (`Automorphic.GeneralLinearCanonicalCuspidalLocalGenericityStatement`).

Then the two-place character identity `DivisionTwoPlaceIdentityStatement` holds, at the
universe levels `u`, `uV`, `uW`. -/
def DivisionTwoPlaceIdentityReductionStatement : Prop :=
  TraceFormula.DivisionAlgebraCuspidalProductTraceComparisonStatement →
    TraceFormula.GeneralLinearCuspidalTestSpectralExpansionStatement →
    TraceFormula.GroupSchemeL2ExactRestrictedTraceFactorizationStatement →
    Automorphic.DivisionHeckeClass.DivisionAlgebraRelativeHeckeClassFinitenessStatement →
    Automorphic.GeneralLinearCanonicalCuspidalLocalGenericityStatement →
    DivisionTwoPlaceIdentityStatement.{u, uV, uW}

end Langlands.JacquetLanglands
