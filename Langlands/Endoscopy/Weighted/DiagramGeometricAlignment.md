# Rational realization of the geometric centralizer comparisons

In Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.2,
p. 148, the comparison with the barred group is geometric and respects
the two Levis. On p. 153, §5.4, aligning the pinnings by an inner
automorphism makes the comparison rational. `DiagramGeometricAlignmentStatement`
formulates the part needed on the Levis for the initial unramified
diagram, with the isomorphisms directed **from** the pinned groups
**to** the connected centralizers. It uses the torus coordinates of
§5.3, pp. 150–151.

## Geometric input

Work over a nonarchimedean local field of characteristic zero, with
separable closure as splitting field. `DiagramCentralizerComparisons`
gives isomorphisms over that closure from the groups at $m,n$ to the
connected centralizers of $\epsilon,\eta$ respectively. Galois
conjugates differ by inner automorphisms. Each comparison identifies
the pinned torus with the corresponding torus of the unramified diagram.
Its map on cocharacters must give the identity in endoscopic coordinates
on the first side. On the second side it must agree with `push` into the
barred ambient torus followed by `L.C.g` into the original lattice.

The statement assumes that $m$ is quasi-split and $n$ has a rational
chamber. The coordinate twist and projection must be those of the Lie
diagram. The last hypothesis says `push` inverts `S.inner`, as in the
[construction of the standard Levi](DiagramCentralizerLevi.md).
The conclusion supplies the lattice and differential comparisons and
charts realizing the inverse differential for all splittings, together
with a [rational alignment](DiagramUnramifiedParameter.md) in those
same charts.

## Reduction to pinned descent

`DiagramGeometricAlignment.vectors` takes the torus centralizing a
maximal split torus of a quasi-split group. A regular rational
cocharacter specifies a base. The compatible pinning constructed
from that cocharacter has the descended torus itself as its rational
torus, so its action on roots and root vectors gives
`DiagramRationalVectors`. The lemma `torus` realizes a lattice
equivalence and its inverse by homomorphisms of split tori and checks
their composites on cocharacters.

Assuming [pinned descent](DiagramPinnedDescent.md), `transport`
obtains a rational isomorphism after an inner correction. It moves
the correcting point through the geometric isomorphism to give
the permitted conjugation in the receiving group. The lemma `integral`
obtains quasi-splitness of this group from the generic and special
fibres of its reductive model. `DiagramCentralizerComparisons.realize`
applies these steps to the two intersected models. It uses the first
torus comparison directly and precomposes the second with the lift
of `S.inner`. This proves existence of the charts and rational
alignment conditional on pinned descent. The full statement also
requires the [differential](DiagramUnramifiedDifferential.md) and its
[realization in those charts](DiagramUnramifiedSplitting.md).
