import Langlands.Global.Factors.CuspidalSupportDataReductionProof
import Langlands.Global.Factors.CuspidalSupportEveryPlaceProof
import Langlands.Global.Factors.CuspidalSupportUniquenessProof

/-!
# The cuspidal support of an automorphic representation of `GL_n`

Getz–Hahn (2024), Theorem 10.7.1 with Corollary 10.7.3 and the sentence after it, read at
every place: every irreducible automorphic operator subquotient of `GL_(r+1)` over a
number field has exactly one cuspidal support in `IsobaricData F`.

The proof applies the reduction `cuspidalSupportDataReduction` to the existence of
cuspidal supports at every place, `cuspidalSupportEveryPlace`, and to the uniqueness of
finite cuspidal supports up to a permutation, `cuspidalSupportUniqueness`. See the paired
Markdown.
-/

set_option autoImplicit false

universe u

namespace Langlands.Global

/-- **The cuspidal support is well defined** (Getz–Hahn 2024, Theorem 10.7.1 and
Corollary 10.7.3, with the sentence after it). The reduction `cuspidalSupportDataReduction`
applied to existence at every place (`cuspidalSupportEveryPlace`, Theorem 10.7.1) and to
finite uniqueness up to a permutation (`cuspidalSupportUniqueness` at the universes `u, u`,
Corollary 10.7.3). -/
theorem cuspidalSupportData : CuspidalSupportDataStatement.{u} :=
  cuspidalSupportDataReduction.{u} cuspidalSupportEveryPlace.{u}
    cuspidalSupportUniqueness.{u, u}

end Langlands.Global
