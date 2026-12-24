# Detecting matching by small central translations

`CentralExtensionStatement` is a consequence of the [matching equation](Matching.md),
[central norm criterion](CentralNorm.md) and [constant term formula](ConstantTerm.md)
over a nonarchimedean local field of characteristic zero. It gives a way to
extend the equation from a set with dense interior without assuming existence
of transfer in the smaller group.

## Testing on a subset

Let $U$ be a subset of the regular auxiliary points with dense interior.
`CentralApproach` requires the following for each strong row $p$ outside $U$.
There are arbitrarily small simultaneous translations by rational central
points $z$ of the source and $w$ of the auxiliary group such that

* $wp\in U$ and the projection of $w$ is the geometric norm of $z$,
* the identity on the neutral centralizer preserves its chosen measure
  under translation by $z$ at each regular source point, and
* translating both pairs leaves the relative transfer factor unchanged.

The smallness condition means that $z$ and $w$ can be chosen in any two
prescribed neighborhoods of the identity. There is no continuity hypothesis
on the absolute factor. Under this condition the raw matching identity on
all strong rows is equivalent to the normalized row equation on the strong
rows of $U$. The point of using the relative factor is that a single scalar
controls every row under any one translation.

## Levi restriction

Take a matching pair and a supplied `RelevantLevi`. The common rows have
dense interior. They require regularity in the auxiliary Levi and upstairs,
together with strong regularity of the corresponding projected points for
the lower and ambient norm charts. In particular the inclusion of auxiliary
points is used before testing the ambient equation.

The two normalized constant terms match if either the source constant term
admits some transfer or `CentralApproach` holds for the common rows in the
lower problem. Conversely, matching of the two constant terms supplies the
first alternative. For a finite family one may use either hypothesis for
each occurrence separately. The stable orbital integral of the weighted
sum of the auxiliary constant terms is then the corresponding weighted sum
of lower transfer rows wherever all these rows are defined. Finally, the
auxiliary constant term is zero in the stable quotient if every applicable
ambient matching locus is empty.

This is a criterion for given Levi occurrences and compatible data. Neither
relevance nor the availability of linked central translations with the
stated factor and measure properties is asserted for an arbitrary datum.
