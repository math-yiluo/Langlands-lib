# Principal labels from Laurent expansions

Let $X$ be integral, topologically Noetherian, smooth of relative dimension
one and separated over an algebraically closed field $k$. Use the family
at the test algebra $R=k$ and coordinates $\delta$ at all points. Fix a
closed point $x$. The coefficient ring of its disc is `atPoint X x R`,
with the residue field factor retained.

`puncture_genericPoint` shows that every point of the puncture over $x$
maps to the generic point of the family. Indeed, the projection to $X$ is
an isomorphism. For any open containing the generic point, spread the
generic lift to the open immersion using `exists_spreadAway`. Take the
excluded set to contain $x$. The puncture maps to this complement by
`punctureOpen`, hence into the given open. The specialization in the other
direction follows from genericity. Now `CurveFrame.stalkLift` gives the
map `punctureGeneric` to `genericTest X` over the family.

Let $a$ be a parameter in $C$ over this test and let $J$ be a commutative
group scheme over $C$. The homomorphism `principalLoop` restricts a
rational point of $a^*J$ along `punctureGeneric` and applies `punctureLoop`
to get its loop on the disc. For $J$ flat and locally of finite
presentation, `localLoopLabel` sends such a loop to the Grassmannian
class of its coset.

For `principalLabels_loop` assume also that $J$ is affine over $C$. Take
a smooth affine group scheme $G$ over $X$, a $G$-space $V$, an invariant
map $\chi:V\to C$, an object of its Higgs fibre at $a$, and a stabilizer
evaluation for $J$ as in `principalLabels`. For every rational point $g$
of $a^*J$ the principal label at $x$ equals `localLoopLabel` of its
`principalLoop`. To prove this, spread $g$ away from a finite set
containing $x$. By `rationalLabels_open` and `extendLabels_mem`, the label
is the class of the trivial torsor with frame given by restricting this
spread to the puncture. The restriction agrees with the generic pullback
because maps into the open complement over the family are unique.
`punctureLoop_class` computes precisely this framed class.
