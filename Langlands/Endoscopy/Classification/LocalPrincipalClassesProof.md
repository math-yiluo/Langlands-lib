# From rational class coverage to normalized orbit transport

`PacketTable.GLComparison.principalClasses` proves `PrincipalClassesStatement`.
For an involutive ambient twist and a second countable connected ordinary
group, the class descent conditions on the principal rows imply
`PrincipalData.CosetTransport`.

The proof uses `principalClasses_of_inputs` with the
[translated factor law](LocalPrincipalTranslatedFactorsProof.md) at universes
`(b,g,g,b,g)` and [strict orbit transport](LocalPrincipalStrictProof.md)
at `(g,b)` for the twisted comparison and `(g,g)` for the ordinary one.

[`PrincipalData.ClassDescent.scalar`](LocalPrincipalClassScalar.md) applies the translated factor law for
each label and each entry of its list. The resulting scalar identities
and class covers are exactly the inputs of `PrincipalData.ScalarClasses.transport`.
This applies the [row comparison](LocalPrincipalClassLevels.md) at each
sufficiently large power, using the strict orbit theorem for the cut
Levi and separately for the ordinary Levis. The [bijection on contributing
orbits](LocalPrincipalClassPairs.md) retains the prescribed map of twisted
source indices. The two tests in each pair use the original levels, and
the ordinary comparisons keep each Weyl label separate.

This implication does not construct the class covers or the transfer
factor data in `ClassDescent`.
