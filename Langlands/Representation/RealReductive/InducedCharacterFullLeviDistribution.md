# The induced character formula for the full Levi

When \(MA=G\), a singleton containing the original element supplies the
Levi conjugacy representatives. Every representative chosen in the definition
of `inducedCharacter` is conjugate to the original element by a member of
\(^{0}G\), and all such elements belong to one Levi conjugacy class.

The split coordinate of each such representative vanishes because it lies in
the full zero Levi. The Levi discriminant equals the ambient discriminant.
The inducing character is invariant under conjugation on the regular locus
of the zero Levi by `fullSliceCharacter_conj`, and the discriminant comparison
identifies that locus with the ambient regular locus in \(^{0}G\).
At a regular element the nonzero discriminant factors cancel, giving
`inducedCharacter_eq_fullLevi`.

The regular locus has full Haar measure in \(^{0}G\) for connected real
points. Its character equality therefore identifies the integrable density
from `hasTraceOn_fullLevi` with the induced density almost everywhere.
`inducedCharacterDistribution_of_fullLevi` gives the resulting trace formula.
