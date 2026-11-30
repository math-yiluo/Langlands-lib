import Langlands.TraceFormula.RationalSphericalPointwise
import Langlands.TraceFormula.GeneralLinearBaseChangeGlobalMatchingProof
import Langlands.TraceFormula.WeilGeneralLinearCuspidalLocalTwistedTraceProof

/-! # The fundamental lemma for unramified cyclic base change of `GL_n` -/

namespace Langlands.BaseChange

open Langlands.TraceFormula

universe u v

/-- The fundamental lemma for unramified cyclic base change of `GL_n`, for every
element of the spherical Hecke algebra (Arthur–Clozel 1989, Ch. 1, Theorem 4.5;
Henniart–Lemaire 2011, I.6.6). -/
theorem fundamentalLemma : FundamentalLemmaStatement.{u, v} :=
  fundamentalLemmaFromTraceInputs.{u, v}
    generalLinearBaseChangeGlobalMatching.{0}
    weilGeneralLinearCuspidalLocalTwistedTrace.{0, 0}

end Langlands.BaseChange
