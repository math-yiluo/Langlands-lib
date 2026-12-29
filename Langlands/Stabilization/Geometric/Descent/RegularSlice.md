# The identity orbit and regular Jordan products

Arthur, *A stable trace formula II. Global descent formulas*, §1,
pp. 11–16, uses the neutral centralizer in the quotient for ordinary
Jordan descent. Its inverse image contains the descendant points
used here. The following observation permits simultaneous basis
changes that preserve the regular orbital normalizations of *A stable
trace formula I. General expansions*, §1, (1.4) and (1.6).

Write \(s\) for the semisimple lift and \(\iota\) for the local
inclusion of the descendant. At each place, \(\iota(y)\) commutes
with \(s\) by the central quotient result
`RationalComponentRatio.commute_of_mem_range_descendantι`. If \(t\)
is the semisimple part of \(y\), then \(s\iota(t)\) is the
semisimple part of \(s\iota(y)\). Indeed the semisimple factors
commute, and the inclusion sends the unipotent factor to a unipotent
point commuting with both. If the product is semisimple, uniqueness
of its Jordan part and injectivity of the inclusion give \(y=t\).

For a `LocalOrbitalMatch` at a regular ambient class, the matched
point \(y\) therefore equals its own semisimple part. Existence of a
Jordan part at this lift follows by translating one for the orbital
class. The descendant label is unipotent modulo the central torus,
so its orbit is the identity class at the chosen component tuple.
This conclusion is about the orbit and allows a central multiple
of the identity as representative.

`ConjugateLines.normalize_identity` makes the change of scale on that
orbit trivial. Start with the normalization that gives conjugation
compatibility and divide all unipotent scales at the tuple by the
scale at the identity orbit, if present. A common factor preserves
compatibility. Every regular unipotent orbital label there already
represents the identity class, and all coordinates away from the
tuple's unipotent block retain their original normalization.
