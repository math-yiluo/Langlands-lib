# Fine moduli of simultaneous normalizations with a relative action

`Langlands.AlgebraicGeometry.relativeEquivariantNormalization` proves
`RelativeEquivariantNormalizationStatement` by applying
`relativeEquivariantNormalization_of_ordinary` to `normalizationModuli`.
The reduction uses the lifting criterion `relativeActionLift`.
This follows the two-cover construction described in
`RelativeEquivariantNormalization`.

For $Y\to X\to A$, let $N$ on $p:B\to A$ be the ordinary universal family.
The lifting criterion supplies a second curve cover $V\to X$ with ordinary
universal family $C$ on $r:D\to A$, and two maps $f,g:B\to D$ over $A$.
For any ordinary family with classifying map $t:S\to B$, the condition for
a lift of the action is $ft=gt$. The criterion also asserts that ordinary
cartesian arrows between families with lifted actions respect those actions.
Both conclusions concern the group scheme over $X$ and arbitrary test
schemes.

In the product construction of this criterion, $V=W\times_X Y$. Let
$Z$ be the source of $N$. The map $g$ classifies the normalization
with source $W\times_X Z$ obtained by taking the product with $W$ over
$X$. The map $f$ classifies its twist by the automorphism
$(w,y)\mapsto(w,wy)$ of $V$.
The projection $V\to Y$ is finite étale by base change and has a section
from the identity of $W$. Pullback along this projection and along its
composite with the inverse automorphism gives the two normalizations.
For a family over $S$, equality of the classifying maps gives a cartesian
comparison from the twist to the product over the identity of $S$. This
is an isomorphism fixing the $W$ coordinate, so its second coordinate
gives a family of translations lifting the action on $Y$. Conversely,
any lifted action defines such a comparison, and ordinary uniqueness
then gives equality of the classifying maps.

Over $(W\times_X W)\times_X Y$, translation by $w_1w_2$ and successive
translation by $w_2$ and $w_1$ give comparisons of the same two families.
Ordinary universality gives uniqueness of the comparison, hence the
multiplication law. Translation by the identity is then an idempotent
bijection and acts as the identity. The same uniqueness over $W\times_X Y$
gives compatibility with cartesian maps. This argument works without
choosing a trivialization of $W$.

For each cover, `IsGenericallyEtaleCurveCover.reducedCurveFamily` verifies
the reduced projective curve hypothesis after change of base to any
parameter scheme. The ordinary universal-family clause of
`normalizationGeometricPoints` now gives bijections on geometric points
for both $p$ and $r$. Thus the two images of any geometric point of $B$
agree by injectivity for $r$, since they lie over the same point of $A$.
The lemma `closed_equalizer` forms the equalizer $i:E\to B$ in the
category of schemes over $A$. Separatedness of $r$ makes $i$ a closed
immersion. Every geometric point of $B$ factors uniquely through $i$,
so $pi$ still gives a bijection on geometric points.
The composite is separated and of finite type because $i$ and $p$ are.

`IsLiftLocus.of_equalizer` identifies existence of a lift with factorization
through $i$ on every test scheme. `IsLiftLocus.exists_universal` equips
the pullback of $N$ to $E$ with a lift and proves both universal properties.
In particular a family over a nonreduced scheme is classified by factoring
its ordinary classifying map through the scheme equalizer. Uniqueness of
the map of normalizing curves follows from ordinary universality and the
pullback square defining the restricted family.
