# Standard reordering from a model of an open subgroup

This construction combines the change of group model with restriction to
an open normal subgroup of finite index. Its application is to the two
vertical arrows in Steps 1 and 2 of AGIKMS, Theorem 6.5.1.

`ReorderDomain` records four conditions on a pair of parabolics with the
same Levi. Each radical has every compact subset contained in a compact
subgroup. The pair satisfies the squared modulus identity, and the standard
integral has full domain on the given inducing module. `Measures` supplies
regular right invariant Haar measures on the target radical and the
intersection, with the Weil formula for the given quotient measure.

Let $K$ be the open normal subgroup of finite index in $G$, containing
both radicals. Suppose $e:H\to K$ is a continuous group isomorphism with
continuous inverse identifying the source parabolic, common Levi and both
radicals on $H$ with the corresponding intersections. Suppose also that
the inducing representation on $H$ is equivariantly equivalent to the
pullback of the restricted inducing representation. The homeomorphism
`chart` between the two integration quotients is induced by $e$ followed
by inclusion. `extend` transports the four conditions under the assumption
that `chart` preserves the quotient measure. The proof uses the pushforward
on the intermediate quotient, `ReorderTransport.transfer` and then
`ConnectedReorder.squared` and `ConnectedReorder.full`. Compact subsets
are pulled back along the two radical isomorphisms and their containing
compact subgroups are pushed forward.

`Measures.map` pushes forward the entire Weil formula along the target
radical isomorphism, its restriction to the intersection and `chart`.
`matched` obtains unimodularity from the compact subgroup condition and
forms the two standard integrals with a common nonzero scalar and a Levi
equivalence. It requires the Levi to be closed. Regularity and full support
of the quotient measure follow from compatibility. For a specified pair
of reordering arrows, `tests` uses the two scalar integral tests and the
two tests for the extension at the identity. The measure in each scalar
test is the image of the common-Levi quotient measure under the conjugation
chart of the lift. The identification of the given arrows with these
integrals still requires those tests.
