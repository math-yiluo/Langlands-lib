# Regular-support transfer for cyclic local automorphic induction

`cyclicInductionRegularTransfer` proves
[`CyclicInductionRegularTransferStatement`](CyclicInductionRegularTransferStatement.md)
in independent universes for the base and extension fields. The
[rank-zero argument](CyclicInductionRegularTransferRankZero.md) uses
the Weil formula on the one-point groups. In positive rank, the proof
implements the regular descent and compact patching of Herb,
*Matching theorems for twisted orbital integrals* (1995), Theorem 1.1,
printed p. 410, Lemmas 2.5–2.6, printed pp. 415–417, and Lemma 3.9 and Theorem 3.10, printed
pp. 427–428. The transfer factor and covariance follow the conventions
of Henniart–Herb, *Automorphic induction for GL(n) (over local
nonarchimedean fields)* (1995), §§3.1–3.8, printed pp. 139–142.

Use normalized Haar measures on the largest compact open subgroups of
the regular centralizers and compatible quotient measures. The
[restriction isomorphism](CyclicInductionRestriction.md) gives equal
centralizer pushforwards, and the determinant-norm identity makes
the character trivial there. The extension-side ordinary orbital
profiles restrict to the open saturated locus of elements that are
regular semisimple in the base group. On this locus the
[transfer factor](CyclicInductionRegularFactor.md) is nonzero,
locally constant, and invariant under extension-group conjugation.

For forward transfer, pull the normalized weighted orbital integral
of the base test back to the extension group and multiply by the
transfer factor. The [weighted chart identities](WeightedRegularOrbitalCharts.md)
give local constancy. The determinant character is trivial on the
embedded extension group, so weighted covariance gives invariance
under extension-group conjugation. The resulting profile vanishes off
the inverse image of the base coefficient image of the test support.
This inverse image is compact by the
[coefficient comparison](CyclicInductionParameters.md) and lies in the
regular restriction parameter image. Descending and extending by zero
gives a compactly supported profile on the extension coefficient
space. The ordinary profile realization theorem supplies an extension
test of the required support.

For reverse transfer, divide the normalized ordinary extension orbital
integrals by the transfer factor. The hypothesis on the extension test
makes this quotient transform by the inverse determinant character
under base-group conjugation, using the normalized common centralizer
measures. In a base chart through a regular restricted class, a fixed
conjugation of the section gives a continuous family of representatives
in the extension group. Pull back the divided profile along this
section and multiply by the character of that fixed conjugator. On a
compact open parameter patch, realize these values by an ordinary
base-group profile and multiply its test by the inverse chart character.
The resulting weighted orbital integral gives the desired value at
every restricted element in the patch, by the two covariance identities.

The image of the extension test support in the base coefficient space
is compact. Cover it by finitely many of the parameter patches and
remove the earlier patches when adding each local realization. The
local tests then have disjoint parameter supports, so on any one
orbit their sum restricts to the corresponding local test. Outside
the union both orbital integrals vanish. This supplies a base test
supported in the regular semisimple locus.

Finally, [common measure scaling](CyclicInductionRegularMeasures.md)
passes each normalized matching identity to all compatible quotient
pairs with equal centralizer pushforwards. Thus both directions give
the quantified `AreKappaMatching` of the statement.
