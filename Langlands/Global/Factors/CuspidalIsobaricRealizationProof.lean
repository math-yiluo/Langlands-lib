import Langlands.Global.Factors.CuspidalInducedConstituentAutomorphyProof
import Langlands.Global.Factors.CuspidalIsobaricRealizationReduction

/-!
# Automorphy of isobaric sums of cuspidal representations at the finite places

Getz–Hahn (2024), Theorem 10.7.5, at the finite places: the local isobaric sums of
the finite components of cuspidal realizations are realized, at every finite place,
in one irreducible automorphic operator subquotient. The proof applies the reduction
`cuspidalIsobaricRealizationReduction` to the theorem
`cuspidalInducedConstituentAutomorphy`. See the paired Markdown for the route and
the sources.
-/

universe u uQ

set_option autoImplicit false

namespace Langlands.Global

/-- **Getz–Hahn, Theorem 10.7.5, at the finite places.** One irreducible automorphic
operator subquotient of `GL_(r+1)` contains, at every finite place `v`, an isobaric
sum of the local components that is a subquotient of their normalized block
induction. -/
theorem cuspidalIsobaricRealization : CuspidalIsobaricRealizationStatement.{u, uQ} :=
  cuspidalIsobaricRealizationReduction cuspidalInducedConstituentAutomorphy

end Langlands.Global
