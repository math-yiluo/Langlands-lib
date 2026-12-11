# The induced character distribution for finite-dimensional inducing data

`RealReductiveGroup.fullSliceCharacter_eq_operatorTrace` identifies the regular
character of a finite-dimensional representation on a full zero slice with the
pointwise trace there. When the split Lie component is trivial, every smooth
compactly supported test is a slice test. The proof takes the trace of the
integrated operator in an orthonormal basis and commutes each diagonal entry
with the Bochner integral. The resulting equality for smooth compactly supported
tests gives almost-everywhere equality after transporting Haar measure to the
full group. Continuity gives equality on the open regular locus.

`ParabolicPair.leviConjugationFiberSum` sums the Levi quotient weights on the
regular part of the conjugation fibre.
`ParabolicPair.leviConjugationFiberSum_eq_inducedCharacter` reindexes this sum at
a strongly regular element by the finite set of Levi conjugacy representatives.
The branch denominator is the nilradical Lang Jacobian times the exponential of
the half sum of roots. `ParabolicPair.sqrt_abs_weylDiscriminant_levi` rewrites its
reciprocal as the ratio of the square roots of the absolute Levi and ambient
Weyl discriminants.

`ParabolicPair.inducedCharacterDistribution_of_finiteDimensional` applies these
identities to a finite-dimensional unitary inducing representation. The zero
Levi is a full slice with trivial split Lie component, so the pointwise trace
agrees with the given regular inducing character wherever the Levi discriminant
is nonzero. The trace and integrability formula of
`ParabolicPair.hasTraceOn_leviConjugationFiberSum` then transfers to the induced
class function because strongly regular elements have full Haar measure.
