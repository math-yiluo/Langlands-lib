# The projection on the two simply connected covers

`DescentFoldCoversStatement` specializes the comparison in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, III.6.1, pp. 376–378, to integral coordinates for the two root
systems. The order used in vol. 2, VII.5.2(1), pp. 815–817, is
$H=\bar H$ followed by $E=G'_\epsilon$. Here the two pinned quasi-split
groups with rational chambers and their torus coordinates are inputs.

## Downstairs coordinates

A `Fold.Placement` gives one character per signed root and an embedding
of the **coroot lattice** into the cocharacters of the chosen torus. The
character evaluated on this lattice must give the prescribed root
functional. Its `pair` records the character and the image of the coroot.
`via X` composes the torus map of the derived cover $X$ with this
embedding, using the image theorem for `DiagramDerivedCover`.

A `Fold.Diagram` uses the fixed torus `S.Usc` for $H$ and the quotient
`S.coinv` for $E$. A single integral functional reads both positive
systems on the quotient, after applying the projection $q$ to the first
set of coroots. For each Galois element, one linear automorphism of the
quotient lattice must transport both sets of coroots according to their
respective Galois actions. `Systems D` gives two independent equalities
of sets of pairs. These are `prePair` on `D.left` and `endoPair` on
`D.right`, with the signed membership tests of `DescentRootFolding`.

## Square and root factors

Given based derived covers $X:G\to H$ and $Y:B\to E$, write $u_X,v_Y$
for `first.via X` and `second.via Y`. The statement asks for a unique
`Triple G B` satisfying the following equality over $\mathbb Q$.

$$
   v_Y j_* = q u_X.
$$

For any given triple, `Square` is equivalent to the existence of `Lifts`.
For every signed root $i$ of $B$, these lift the pair at $X(\tau i)$
to $a_i$ and the pair at $Y(i)$ to $b_i$, with `Matched` and multiplier
$\operatorname{period}(a_i)\operatorname{scale}(b_i)$. This statement
places no condition on local test functions.

The internal reduction uses the two orbit identifications and the integral
projection and restriction identities in `Fold.Laws`. They give the scaled
Cartan identity by transposition. The common height compares signs. The
common Galois transports preserve the matched rays and the factors by
reducedness on the second side. This gives the data for
`DescentCartanCoverStatement`. Checking the square on covering coroots
suffices because they span. Injectivity on the second coroot lattice
then determines the rational pushforward. No assertion here produces
`Systems D` for an arbitrary choice of groups or coordinates.
